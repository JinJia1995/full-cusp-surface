import FriedrichsActualKernels
import FriedrichsPureSpatialRemainder
import RegSlab

namespace Cusp.LocalConstruction
open MeasureTheory Cusp Cusp.Chain Cusp.Reg Set Strip
open scoped ContDiff ENNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def embedLo (p q : ℝ) : Point 2 := ![-1, -p/2, -q/2]
def embedUp (p q : ℝ) : Point 2 := ![1, p/2, q/2]

omit [Fact (0 < p)] [Fact (0 < q)] in
private theorem embeddedBox_subset : Icc (embedLo p q) (embedUp p q) ⊆ kernelCell p q := by
  intro x hx
  change x 0 ∈ univ ∧ x 1 ∈ Icc (-p/2) (p/2) ∧ x 2 ∈ Icc (-q/2) (q/2)
  exact ⟨mem_univ _, ⟨hx.1 1, hx.2 1⟩, ⟨hx.1 2, hx.2 2⟩⟩

omit [Fact (0 < p)] [Fact (0 < q)] in
private theorem cover3_add_local (x y : Point 2) :
    cover3 (p := p) (q := q) (x+y) = cover3 x + cover3 y := by
  simp [cover3, AddCircle.coe_add]

private theorem covered_box_integral_le (x : Point 2)
    (g : Cylinder3 p q → ℝ) (hg : Integrable g volume) (hn : ∀ y, 0 ≤ g y) :
    (∫ z : Icc (embedLo p q) (embedUp p q), g (cover3 (x + z.val))
      ∂Cell.cellVolume (embedLo p q) (embedUp p q)) ≤ ∫ y, g y := by
  have hpres : MeasurePreserving (fun z : Point 2 => cover3 (p := p) (q := q) (x+z))
      (volume.restrict (kernelCell p q)) volume := by
    simpa only [Function.comp_apply, cover3_add_local, add_comm (cover3 x)] using
      (cylinder3_translation (cover3 (p := p) (q := q) x)).comp covered_displacement_preserves
  have hcomp : IntegrableOn (fun z : Point 2 => g (cover3 (x+z))) (kernelCell p q) :=
    (hpres.integrable_comp hg.aestronglyMeasurable).mpr hg
  unfold Cell.cellVolume
  rw [integral_subtype_comap measurableSet_Icc (fun z : Point 2 => g (cover3 (x+z)))]
  calc
    _ ≤ ∫ z in kernelCell p q, g (cover3 (x+z)) :=
      setIntegral_mono_set hcomp
        (Filter.Eventually.of_forall fun z => hn (cover3 (x+z)))
        embeddedBox_subset.eventuallyLE
    _ = _ := by
      have hgm : AEStronglyMeasurable g
          (Measure.map (fun z : Point 2 => cover3 (x+z))
            (volume.restrict (kernelCell p q))) := by
        rw [hpres.map_eq]
        exact hg.aestronglyMeasurable
      rw [← integral_map hpres.measurable.aemeasurable hgm, hpres.map_eq]

local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "ax₀" => (fun j : Option (Fin 3) => Option.elim j (0 : Point 2) ax)

private theorem unmapSpatial (β : List (Option (Fin 3))) (hb : none ∉ β) :
    ∃ a : List (Fin 3), β = a.map some := by
  induction β with
  | nil => exact ⟨[],rfl⟩
  | cons j β ih =>
    obtain ⟨a, ha⟩ := ih (fun h => hb (List.mem_cons_of_mem _ h))
    cases j with
    | none => exact False.elim (hb List.mem_cons_self)
    | some j => exact ⟨j::a,by simp [ha]⟩

omit [Fact (0 < p)] [Fact (0 < q)] [CompleteSpace E] in
private theorem mixed_ax_zero (a : List (Fin 3)) :
    mixed ax a (fun _ : Point 2 => (0 : E)) = fun _ => 0 := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    rw [mixed_cons, show directional ax j (fun _ => (0 : E)) = fun _ => 0 by
      funext y; simp [directional], ih]

/-- Fixed-width cell Sobolev control, recentered at an arbitrary point.
The right side uses the entire product-measure cylinder and the same
constant for every center. The supplied J are actual spatial jet
representatives on the quotient. -/
theorem cylinder_low_from_six
    : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Point 2 → E), ContDiff ℝ ∞ u →
      ∀ (J : List (Fin 3) → Cylinder3 p q → E) (M : ℝ), 0 ≤ M →
      (∀ α, α.length ≤ 6 → MemLp (J α) 2 volume) →
      (∀ α, α.length ≤ 6 → ∀ y, mixed ax α u y = J α (cover3 y)) →
      (∀ α, α.length ≤ 6 → (∫ y, ‖J α y‖^2) ≤ M) →
      ∀ (x : Point 2) (α : List (Fin 3)), α.length ≤ 3 →
          ‖mixed ax α u x‖ ≤ C * Real.sqrt M := by
  have hp : 0 < p := Fact.out
  have hq : 0 < q := Fact.out
  have hw (i : Fin 3) : embedLo p q i < embedUp p q i := by
    fin_cases i <;> simp [embedLo, embedUp] <;> linarith
  obtain ⟨A,hA,embed⟩ := low_uniform (E := E) (K := 2) (N := 5)
    hw (ContinuousLinearMap.id ℝ (Point 2)) ax₀ none some
    (fun _ => Option.some_ne_none _) (fun _ => rfl) (by decide)
  let B : Finset (List (Option (Fin 3))) := Cell.spatialWords none 6
  refine ⟨A * Real.sqrt B.card, by positivity, ?_⟩
  intro u hu J M hM hJL hJ hB x α ha
  have hz : (0 : Point 2) ∈ Icc (embedLo p q) (embedUp p q) := by
    constructor <;> intro j <;> fin_cases j <;> simp [embedLo, embedUp] <;> linarith
  let z : Icc (embedLo p q) (embedUp p q) := ⟨0,hz⟩
  have he := embed x u (fun _ => (0 : E)) hu contDiff_const (α.map some)
    (by simpa using ha) (by simp) z
  have hW (β : List (Option (Fin 3))) (hb : β ∈ B) :
      (∫ y : Icc (embedLo p q) (embedUp p q),
        ‖mixed ax₀ β u (x+y.val) - mixed ax₀ β (fun _ => (0 : E)) (x+y.val)‖^2
        ∂Cell.cellVolume (embedLo p q) (embedUp p q)) ≤ M := by
    obtain ⟨hlen,hn⟩ := Cell.mem_spatialWords.mp hb
    obtain ⟨a,rfl⟩ := unmapSpatial β hn
    have ha : a.length ≤ 6 := by simpa using hlen
    simp only [mixed_spatial_word_map, mixed_ax_zero, sub_zero]
    simp_rw [hJ a ha]
    exact (covered_box_integral_le x _ ((hJL a ha).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (fun _ => sq_nonneg _)).trans (hB a ha)
  have hmass : (∫ y : Icc (embedLo p q) (embedUp p q), Entry.spatialDensity ax₀ none 5
        u (fun _ => (0 : E)) (x + (ContinuousLinearMap.id ℝ (Point 2)) y.val)
        ∂Cell.cellVolume (embedLo p q) (embedUp p q)) ≤ (B.card : ℝ)*M := by
    unfold Entry.spatialDensity
    rw [integral_finset_sum]
    · simpa only [B, Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun β hb => hW β hb)
    · intro β _
      apply Spatial.integrable_slice _
      have hc := ((Composition.smooth ax₀ β hu).continuous.sub
        (Composition.smooth ax₀ β (contDiff_const (c := (0 : E)))).continuous).norm.pow 2
      exact hc.comp (continuous_const.add continuous_subtype_val)
  rw [mixed_spatial_word_map, mixed_spatial_word_map, mixed_ax_zero] at he
  simp only [z, ContinuousLinearMap.id_apply, add_zero, sub_zero] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass) hA).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring))

/-- On the three-cylinder, a uniform pointwise bound costs only two
spatial derivatives, with a constant independent of the center. -/
theorem cylinder_sup_from_two :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Point 2 → E), ContDiff ℝ ∞ u →
      ∀ (J : List (Fin 3) → Cylinder3 p q → E) (M : ℝ),
      (∀ α, α.length ≤ 2 → MemLp (J α) 2 volume) →
      (∀ α, α.length ≤ 2 → ∀ y, mixed ax α u y = J α (cover3 y)) →
      (∀ α, α.length ≤ 2 → (∫ y, ‖J α y‖^2) ≤ M) →
      ∀ x, ‖u x‖ ≤ C * Real.sqrt M := by
  have hp : 0 < p := Fact.out
  have hq : 0 < q := Fact.out
  have hw (i : Fin 3) : embedLo p q i < embedUp p q i := by
    fin_cases i <;> simp [embedLo, embedUp] <;> linarith
  obtain ⟨A,hA,embed⟩ := Cell.cell_embedding (F := E) hw
    (ContinuousLinearMap.id ℝ (Point 2)) ax₀ none some
    (fun _ => Option.some_ne_none _) (fun _ => rfl) 3 le_rfl
  let B : Finset (List (Option (Fin 3))) := Cell.spatialWords none (Weights.sob 3)
  refine ⟨A * B.card,by positivity,?_⟩
  intro u hu J M hJL hJ hB x
  have hz : (0 : Point 2) ∈ Icc (embedLo p q) (embedUp p q) := by
    constructor <;> intro j <;> fin_cases j <;> simp [embedLo, embedUp] <;> linarith
  let z : Icc (embedLo p q) (embedUp p q) := ⟨0,hz⟩
  have he := embed x u hu z
  simp only [z, ContinuousLinearMap.id_apply, add_zero] at he
  have hW (β : List (Option (Fin 3))) (hb : β ∈ B) :
      Exchange.size (Cell.cellVolume (embedLo p q) (embedUp p q)) 1
        (fun y : Icc (embedLo p q) (embedUp p q) => mixed ax₀ β u (x+y.val)) ≤ Real.sqrt M := by
    obtain ⟨hlen,hn⟩ := Cell.mem_spatialWords.mp hb
    obtain ⟨a,rfl⟩ := unmapSpatial β hn
    have ha : a.length ≤ 2 := by simpa [Weights.sob] using hlen
    simp only [Exchange.size,Pi.one_apply,one_mul,mixed_spatial_word_map]
    apply Real.sqrt_le_sqrt
    simp_rw [hJ a ha]
    exact (covered_box_integral_le x _ ((hJL a ha).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (fun _ => sq_nonneg _)).trans (hB a ha)
  rw [mul_assoc]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hA)
  exact (Finset.sum_le_sum hW).trans_eq (by simp [Finset.sum_const,nsmul_eq_mul])

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_low_from_six

#print axioms Cusp.LocalConstruction.cylinder_sup_from_two

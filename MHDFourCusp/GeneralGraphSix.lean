import MHDFourCusp.GraphEnergySix

/-!
# Six graph derivatives measured from the actual exterior state
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8700
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Six.Centered
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {K : Set State} {B H L : ℝ} {u₀ : State}
  {R : ℝ → ℝ} {s : ℝ} {U : Field} {α : List (Fin 3)} {N : ℕ}

structure PhysicalEnergy (u₀ : State) (R : ℝ → ℝ) (s : ℝ) (U : Field) (L : ℝ) : Prop where
  base : IntegrableOn (square R s (U - fun _ => u₀)) cylinder ∧
    normSq R s (U - fun _ => u₀) ≤ L
  spatial : ∀ k, 1 ≤ k → k ≤ 6 → ∀ β : Word k,
    IntegrableOn (square R s (spaceJet β U)) cylinder ∧ normSq R s (spaceJet β U) ≤ L

theorem PhysicalEnergy.nonneg (h : PhysicalEnergy u₀ R s U L) : 0 ≤ L :=
  (integral_nonneg (fun _ => sq_nonneg _)).trans h.base.2

/-- Extract a single physical jet from the existing total square sum. -/

theorem PhysicalEnergy.of_raw_smooth (hR : ContDiff ℝ ∞ R)
    (hu : ∀ y, ContDiffAt ℝ ∞ U (push R (event s y))) (hn : 6 ≤ N)
    (hi : IntegrableOn (squares R s (raw N (U - fun _ => u₀))) cylinder)
    (hl : energy R s (raw N (U - fun _ => u₀)) ≤ L) :
    PhysicalEnergy u₀ R s U L := by
  have hw (y) : ContDiffAt ℝ ∞ (U - fun _ => u₀) (push R (event s y)) :=
    (hu y).sub contDiffAt_const
  have he := fun {n : ℕ} (h₁ : n ≤ N) => of_raw_one (s := s) (R := R)
    hR hw hi hl h₁
  constructor
  · simpa only [spaceJet_zero] using he (Nat.zero_le N) (fun _ => 0)
  · intro k hk hm β
    simpa only [spaceJet_sub_background β hk] using he (hm.trans hn) β

private theorem sum_integral {ι : Type} [Fintype ι] {Y : ι → Field}
    (h : ∀ i, IntegrableOn (square R s (Y i)) cylinder ∧ normSq R s (Y i) ≤ L) :
    IntegrableOn (squares R s Y) cylinder ∧ energy R s Y ≤ Fintype.card ι * L := by
  let f (i : ι) := square R s (Y i)
  have hi (i) (_ : i ∈ (Finset.univ : Finset ι)) :
      Integrable (f i) (volume.restrict cylinder) := (h i).1
  refine ⟨integrable_finset_sum Finset.univ hi,?_⟩
  change (∫ z in cylinder, ∑ i, f i z) ≤ _
  rw [integral_finset_sum Finset.univ hi]
  simpa only [Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => ∫ z in cylinder, f i z) L
      (fun i _ => (h i).2)

theorem PhysicalEnergy.positive (h : PhysicalEnergy u₀ R s U L) :
    IntegrableOn (squares R s (positiveSix U)) cylinder ∧
      energy R s (positiveSix U) ≤ Fintype.card PositiveSix * L :=
  sum_integral fun i => h.spatial (i.1.val+1) (by omega) (by omega) i.2

theorem control_trace {C : ℝ} (h : Slice K B H R s U) (e : PhysicalEnergy u₀ R s U L)
    (hb : ∀ z ∈ cylinder, ‖cylinderJet α (restrictGraph R s U) z‖ ≤
      C * spatialSix U (push R (event s z))) :
    IntegrableOn (fun z => ‖cylinderJet α (restrictGraph R s U) z‖^2) cylinder ∧
      (∫ z in cylinder, ‖cylinderJet α (restrictGraph R s U) z‖^2) ≤ cost C * L := by
  obtain ⟨hi,hu⟩ := e.positive
  let A := C^2 * (Fintype.card PositiveSix : ℝ)
  have ha : 0 ≤ A := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hp (z) (hz : z ∈ cylinder) :
      ‖cylinderJet α (restrictGraph R s U) z‖^2 ≤ A*squares R s (positiveSix U) z := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2).trans ?_
    rw [mul_pow]
    unfold A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (length_square _ _) (sq_nonneg _)
  have hh := ((h.contDiff α).continuous.norm.pow 2).continuousOn (s := cylinder)
  obtain ⟨hv,hv'⟩ := squeeze hh (fun _ _ => sq_nonneg _) (Integrable.const_mul hi A) hp
  rw [integral_const_mul] at hv'
  exact ⟨hv,hv'.trans ((mul_le_mul_of_nonneg_left hu ha).trans_eq (mul_assoc _ _ _).symm)⟩

theorem graph_six_positive (u₀ : State) (hK : IsCompact K) (ho : K ⊆ Ω) (B H : ℝ) :
    ∃ C > (0:ℝ), ∀ {R s U L}, Six.Slice K B H R s U → PhysicalEnergy u₀ R s U L →
      ∀ α : List (Fin 3), 1 ≤ α.length → α.length ≤ 6 →
        IntegrableOn (fun z => ‖cylinderJet α (restrictGraph R s U) z‖^2) cylinder ∧
        (∫ z in cylinder, ‖cylinderJet α (restrictGraph R s U) z‖^2) ≤ C*L := by
  obtain ⟨A,_,ha⟩ := graph_six_pointwise hK ho B H
  refine ⟨max 1 (Six.cost A),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro R s U L h e α hα hb
  obtain ⟨hi,hl⟩ := control_trace h e (ha h α hα hb)
  exact ⟨hi,hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) e.nonneg)⟩

/-- The conclusion is definitionally the ordered graph-restart Six
predicate on the background-subtracted trace. -/
theorem graph_six_energy (u₀ : State) (hK : IsCompact K) (ho : K ⊆ Ω) (B H : ℝ) :
    ∃ C > (0:ℝ), ∀ {R s U L}, Six.Slice K B H R s U → PhysicalEnergy u₀ R s U L →
      ∀ α : List (Fin 3), α.length ≤ 6 →
        IntegrableOn (fun z => ‖cylinderJet α (restrictGraph R s U - fun _ => u₀) z‖^2) cylinder ∧
        (∫ z in cylinder, ‖cylinderJet α (restrictGraph R s U - fun _ => u₀) z‖^2) ≤ C*L := by
  obtain ⟨A,_,ha⟩ := graph_six_positive u₀ hK ho B H
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro R s U L h e α hb
  by_cases hα : 1 ≤ α.length
  · rw [cylinderJet_sub_background hα]
    obtain ⟨hi,hl⟩ := ha h e α hα hb
    exact ⟨hi,hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) e.nonneg)⟩
  · have he : α = [] := List.length_eq_zero_iff.mp (by omega)
    subst α
    exact ⟨e.base.1,e.base.2.trans (le_mul_of_one_le_left e.nonneg (le_max_left _ _))⟩

end MHDFourCusp.MHD.CartesianEnergy.Six.Centered
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Six.Centered.PhysicalEnergy.nonneg
#print axioms MHDFourCusp.MHD.CartesianEnergy.Six.Centered.PhysicalEnergy.of_raw_smooth
#print axioms MHDFourCusp.MHD.CartesianEnergy.Six.Centered.PhysicalEnergy.positive
#print axioms MHDFourCusp.MHD.CartesianEnergy.Six.Centered.control_trace
#print axioms MHDFourCusp.MHD.CartesianEnergy.Six.Centered.graph_six_positive
#print axioms MHDFourCusp.MHD.CartesianEnergy.Six.Centered.graph_six_energy

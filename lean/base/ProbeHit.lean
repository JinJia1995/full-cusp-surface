import ProbeData
import RawTime

/-!
# A spatial derivative of the time coefficient under a test density

One extra time letter costs at most three tenths of a power of the
minimum spacing. The square root of the test density pays for this loss.
The square root of the actual spacing, supplied by the derivative of J,
then leaves the original energy norm of the graph derivative.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Frozen
open scoped ContDiff

theorem probe_shift_weight {μ η : ℝ} (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hη : η ≤ μ ^ ((3:ℝ)/5)) (s n p : ℝ) :
    ρ μ s n p ^ 2 * η ≤ ρ μ s n (p+1) ^ 2 := by
  have ht := SquareRoot.shift_weight s n p hμ h1
  have he : μ ^ ((3:ℝ)/5) * (μ ^ (-(3:ℝ)/10))^2 = 1 := by
    rw [sq, ← Real.rpow_add hμ, ← Real.rpow_add hμ]
    norm_num
  have hp : 0 ≤ ρ μ s n p := (Real.rpow_pos_of_pos hμ _).le
  refine (mul_le_mul_of_nonneg_left hη (sq_nonneg _)).trans ?_
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp ht 2)
    (Real.rpow_pos_of_pos hμ _).le).trans_eq ?_
  rw [mul_pow, ← mul_assoc, he, one_mul]

namespace Setup

variable {κ ι E D Ω T : Type*} [Fintype ι] [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {q r : T → D → Q ι E} {f : T → D → ℝ}
  {K W : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ R : ℝ}
  (h : Setup m P d N e t X q r f K B L C D₀)
include h

theorem probe_time_word (β : List κ) (hβ : β.length+1 ≤ N-1) :
    Control m (probeFamily m P d N e t X q r)
      (Slice.weight (probeFamily m P d N e t X q r) d (β.length+1) (β.count t))
      (fun u z => Real.sqrt (P.J u.s z) *
        ‖mixed e (t :: β) (q u.s-r u.s) (X u.s z)‖) := by
  refine of_size (C := 1) (fun u =>
    (P.cont u.s).sqrt.mul (h.energy.continuous (t :: β) u.s).norm) zero_le_one ?_
  intro u
  let w := Slice.weight P d (β.length+1) (β.count t) u.s
  let v := Slice.weight P d (t :: β).length ((t :: β).count t) u.s
  let g := fun z => mixed e (t :: β) (q u.s-r u.s) (X u.s z)
  let G := fun z => Real.sqrt (P.J u.s z) * ‖g z‖
  have cg : Continuous g := h.energy.continuous (t :: β) u.s
  have cG : Continuous G := (P.cont u.s).sqrt.mul cg.norm
  have hj (z : Ω) : 0 ≤ P.J u.s z := (P.pos u.s).le.trans (P.lo u.s z)
  have hp (z : Ω) : 0 ≤ u.η z := (P.pos u.s).le.trans (u.lo z)
  have hw (z : Ω) : w^2 * u.η z ≤ v^2 := by
    simp only [w,v,Slice.weight,List.count_cons_self,List.length_cons,Nat.cast_succ]
    exact probe_shift_weight (P.pos u.s) (P.small u.s) (u.hi z) _ _ _
  change w * Exchange.size m u.η G ≤ 1 * P.F u.s
  rw [one_mul]
  refine le_trans ?_ (h.energy.weighted (t :: β) (by rw [List.length_cons]; omega) u.s)
  change w * Exchange.size m u.η G ≤ v * Exchange.size m (P.J u.s) g
  have hpv : 0 ≤ v * Exchange.size m (P.J u.s) g :=
    mul_nonneg (Slice.positive _ _ _ _ _).le (Real.sqrt_nonneg _)
  refine le_of_sq_le_sq ?_ hpv
  rw [mul_pow, mul_pow, Exchange.size_sq (Filter.Eventually.of_forall hp),
    Exchange.size_sq (Filter.Eventually.of_forall hj), ← integral_const_mul,
    ← integral_const_mul]
  refine integral_mono ((int_sq m u.cont cG).const_mul _)
    ((int_sq m (P.cont u.s) cg).const_mul _) ?_
  intro z
  have he : ‖G z‖^2 = P.J u.s z * ‖g z‖^2 := by
    rw [Real.norm_eq_abs, sq_abs]
    exact (mul_pow _ _ 2).trans (congrArg (· * ‖g z‖^2) (Real.sq_sqrt (hj z)))
  dsimp only
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw z) (mul_nonneg (hj z) (sq_nonneg _))

variable [DecidableEq ι] [FiniteDimensional ℝ E] {b : Normal.Symbols ι E}
  {a : κ} {y : ι → κ}

theorem probe_hit (p : NormalRows.Region b K W)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (hj : ∀ i, i ≠ t → ∀ s z, |SpatialHits.Jhit e i (q s) (X s z)| ≤
      R * Real.sqrt (P.J s z)) (Λ : Output ι E →L[ℝ] ℝ) :
    ∀ j : Index κ ι E, j.1 = t → ∀ i, i ≠ t → ∀ β : List κ, β.length+1 ≤ N-1 →
      Control m (probeFamily m P d N e t X q r)
        (Slice.weight (probeFamily m P d N e t X q r) d (β.length+1) (β.count t))
        (fun u z => mixed e [i] (entry b t a y Λ j ∘ q u.s) (X u.s z) *
          mixed e (t :: β) ((component j ∘ q u.s) - (component j ∘ r u.s)) (X u.s z)) := by
  have hq := (h.data p.compact).state
  rintro ⟨l,k⟩ (hl : l = t) i hi β hβ
  subst l
  cases k with
  | inr j =>
    refine (Control.zero m _ _ (E := ℝ)).of_eq ?_
    intro u z
    exact mul_eq_zero_of_left (time_entry_G e i t a y b Λ (q u.s) hta hy (X u.s z) j) _
  | inl j =>
    let A := timeState Λ (hvec ι E j)
    let Z := component (κ := κ) (t, Sum.inl j)
    let D₁ := max 0 R
    have hD : 0 ≤ D₁ := le_max_left _ _
    refine (h.probe_time_word β hβ).scale (C := D₁ * ‖A‖ * ‖Z‖) (by positivity) ?_
    intro u z
    let x := X u.s z
    have hA : ‖mixed e [i] (entry b t a y Λ (t,.inl j) ∘ q u.s) x‖ ≤
        D₁ * Real.sqrt (P.J u.s z) * ‖A‖ := by
      change ‖Commutator.directional e i _ x‖ ≤ _
      rw [time_entry_H e i t a y b Λ (hq u.s) hta hy x j, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      exact (hj i hi u.s z).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    have hZ := Composition.projection_difference e (t :: β) (hq u.s) (h.ref u.s) Z x
    rw [← Pi.sub_apply, ← Chain.mixed_sub e _ (hq u.s) (h.ref u.s)] at hZ
    rw [norm_mul]
    refine (mul_le_mul hA hZ (norm_nonneg _) ((norm_nonneg _).trans hA)).trans_eq ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_norm]
    dsimp only [x]
    ring

end Setup
end Cusp.StripNorm

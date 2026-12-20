import Probe

/-!
# Composition estimates with a variable test density

Read the bound for a single derivative from the mass of the probe.
All pointwise bounds remain those of the original graph. In particular
the smallness condition on the energy is unchanged, and no embedding on
a smaller spatial region is needed.
-/
namespace Cusp.StripNorm.Setup
open MeasureTheory Slice Weights Chain Frame
open scoped ContDiff

variable {κ ι E D Ω T : Type*} [Fintype ι] [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {q r : T → D → Q ι E} {f : T → D → ℝ}
  {K : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ : ℝ}
  (h : Setup m P d N e t X q r f K B L C D₀)
include h

theorem probe_weight (α : List κ) (ha : α.length < N) (u : Probe m P d N e t X q r) :
    Slice.weight P d α.length (α.count t) u.s *
      Exchange.size m u.η (fun z => mixed e α (q u.s-r u.s) (X u.s z)) ≤ 2 * P.F u.s := by
  let w := Slice.weight P d α.length (α.count t) u.s
  let v := fun z => mixed e α (q u.s-r u.s) (X u.s z)
  let U := coreInput d N (P.μ u.s) e t (q u.s) (r u.s) (X u.s)
  have hu : Continuous U := continuous_finset_sum _ fun β _ =>
    continuous_const.mul ((h.energy.continuous β u.s).norm.pow 2)
  have hp (z : Ω) : 0 ≤ u.η z := (P.pos u.s).le.trans (u.lo z)
  have he (z : Ω) : w^2 * ‖v z‖^2 ≤ U z := by
    have hw : P.μ u.s ^ (2 * lowPower d t α) = w^2 :=
      squared_weight P d α.length (α.count t) u.s
    rw [← hw]
    exact Finset.single_le_sum
      (f := fun β => P.μ u.s ^ (2 * lowPower d t β) *
        ‖mixed e β (q u.s-r u.s) (X u.s z)‖^2)
      (fun _ _ => mul_nonneg (Real.rpow_nonneg (P.pos u.s).le _) (sq_nonneg _))
      (mem_lowWords.mpr ha)
  apply le_of_sq_le_sq _ (mul_nonneg zero_le_two (P.nonneg _))
  rw [mul_pow, Exchange.size_sq (Filter.Eventually.of_forall hp), ← integral_const_mul]
  refine (integral_mono ((int_sq m u.cont (h.energy.continuous α u.s)).const_mul (w^2))
    (Spatial.integrable_slice m (u.cont.mul hu)) ?_).trans (u.mass.trans ?_)
  · intro z
    dsimp only
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he z) (hp z)
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem probe_data (hk : IsCompact K) :
    ∃ D₁ : ℝ, Composition.Data m (probeFamily m P d N e t X q r) d (N-1) e t
      (fun u => X u.s) (fun u => q u.s) (fun u => r u.s) K D₁ := by
  have g := h.data hk
  let c := max C (Embedding.constant B 1 L D₀)
  have hN : 0 < N := by have := h.room; unfold sob at *; omega
  have hc : c ≤ max c 2 := le_max_left _ _
  refine ⟨max c 2,g.dim,hk,g.convex,fun u => g.cont u.s,fun u => g.state u.s,
    fun u => g.ref u.s,fun u => g.here u.s,fun u => g.there u.s,
    fun α ha u z => (g.background α (by omega) u.s z).trans hc,
    fun α => (g.bounds.nonneg α).trans hc, fun α u => g.bounds.cont α u.s,?_,
    fun α ha u z => (g.bounds.low α ha u.s z).trans hc,?_⟩
  · intro α ha u
    have hsize := h.probe_weight α (by omega) u
    refine le_trans ?_ (hsize.trans (mul_le_mul_of_nonneg_right
      (le_max_right c 2) (P.nonneg _)))
    apply le_of_eq
    simp only [Composition.magnitude, Exchange.size, probeFamily, Slice.weight,
      Chain.mixed_sub e α (h.field u.s) (h.ref u.s), Pi.sub_apply, norm_norm]
  · intro α ha hn u z
    exact (g.bounds.high α ha (by omega) u.s z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (P.nonneg u.s))
        (Real.rpow_nonneg (P.pos u.s).le _))

end Cusp.StripNorm.Setup

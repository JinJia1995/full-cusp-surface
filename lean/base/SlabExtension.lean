import CartesianSystem

/-!
# Smooth periodic representatives up to an interior time

To use a spatial estimate for globally smooth functions, we change only
the time coordinate. The change is the identity on an open neighborhood
of the entire past up to b. At and beyond T the new time equals b.
This keeps all evaluations in the region of smoothness, even when the
original field is arbitrary at its terminal time.
-/

namespace Cusp.Cartesian
open Set Filter Reg
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R b : ℝ} {hr : 0 < R} {period : Fin n → ℝ} {hp : ∀ i, 0 < period i}

theorem slab_extension {W : Space n → E} {T : ℝ}
    (per : ∀ j, Function.Periodic W ((axes hr period hp).period j))
    (sm : ∀ x, time n x < T → ContDiffAt ℝ ∞ W x) (hb : b < T) :
    ∃ V : Space n → E, ContDiff ℝ ∞ V ∧ (∀ j, Function.Periodic V ((axes hr period hp).period j)) ∧
      ∀ x, time n x ≤ b → V =ᶠ[𝓝 x] W := by
  let d := (T-b)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hb)
  let w := fun s => coneStep ((T-s)/d)
  let τ := fun s => (1-w s)*b + w s*s
  have hw : ContDiff ℝ ∞ w := coneStep_smooth.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hτ : ContDiff ℝ ∞ τ :=
    ((contDiff_const.sub hw).mul contDiff_const).add (hw.mul contDiff_id)
  have range (s : ℝ) : τ s < T := by
    by_cases hs : s < T
    · have low : 0 ≤ w s := coneStep_nonneg _
      have high : w s ≤ 1 := coneStep_le_one _
      exact (convex_Iio (𝕜 := ℝ) T) (show b ∈ Iio T from hb) (show s ∈ Iio T from hs)
        (sub_nonneg.mpr high) low (sub_add_cancel _ _)
    · have zero : w s = 0 := coneStep_zero
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hs)) hd.le)
      simpa only [τ,zero,sub_zero,one_mul,zero_mul,add_zero] using hb
  let P := fun x : Space n => x + (τ (time n x) - time n x) • e none
  have smooth : ContDiff ℝ ∞ P :=
    contDiff_id.add (((hτ.comp (time n).contDiff).sub (time n).contDiff).smul contDiff_const)
  have read (x : Space n) : time n (P x) = τ (time n x) := by
    simp only [P,map_add,map_smul,(axes hr period hp).time,smul_eq_mul,mul_one,add_sub_cancel]
  refine ⟨W ∘ P,contDiff_iff_contDiffAt.mpr fun x =>
    (sm (P x) (by rw [read]; exact range _)).comp x smooth.contDiffAt,?_,?_⟩
  · intro j x
    have fixed : time n ((axes hr period hp).period j) = 0 := by
      simp [time,e]
    simp only [Function.comp_apply,P,map_add,fixed,add_zero]
    rw [add_right_comm]
    exact per j _
  · intro x hx
    have lt : time n x < T-d := by dsimp [d]; linarith only [hx,hb]
    filter_upwards [((time n).continuous.tendsto x).eventually (gt_mem_nhds lt)] with y hy
    have one : w (time n y) = 1 := by
      apply coneStep_one
      apply (one_le_div hd).mpr
      change time n y < T-d at hy
      linarith only [hy]
    simp only [Function.comp_apply,P,τ,one,sub_self,zero_mul,one_mul,zero_add,zero_smul,add_zero]

/-- Early indices may terminate before b. A constant field at each of
these indices leaves the eventual estimates unchanged. -/
theorem slab_extensions {W : ℕ → Space n → E} {T : ℕ → ℝ}
    (per : ∀ i j, Function.Periodic (W i) ((axes hr period hp).period j))
    (sm : ∀ i x, time n x < T i → ContDiffAt ℝ ∞ (W i) x)
    (hb : ∀ᶠ i in atTop, b < T i) :
    ∃ V : ℕ → Space n → E, (∀ i, ContDiff ℝ ∞ (V i)) ∧
      (∀ i j, Function.Periodic (V i) ((axes hr period hp).period j)) ∧
      ∀ᶠ i in atTop, ∀ x, time n x ≤ b → V i =ᶠ[𝓝 x] W i := by
  have each (i : ℕ) : ∃ F : Space n → E, ContDiff ℝ ∞ F ∧
      (∀ j, Function.Periodic F ((axes hr period hp).period j)) ∧
      (b < T i → ∀ x, time n x ≤ b → F =ᶠ[𝓝 x] W i) := by
    by_cases hi : b < T i
    · obtain ⟨F,hF,hP,hG⟩ := slab_extension (per i) (sm i) hi
      exact ⟨F,hF,hP,fun _ => hG⟩
    · exact ⟨fun _ => 0,contDiff_const,fun _ _ => rfl,fun h => (hi h).elim⟩
  choose V smooth periodic germ using each
  exact ⟨V,smooth,periodic,hb.mono fun i hi => germ i hi⟩

end Cusp.Cartesian

namespace Cusp.StripNorm
open Set Filter MeasureTheory SimpleWave Strip
open scoped Topology

variable {ι κ E : Type} {D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R v : ℝ}
  {ax : Axes e t a y θ l lo up R} {m : Measure (ℝ × Icc lo up)}
  [Fintype κ] [DecidableEq κ]

/-- Slice norms only compare pairs in a tail of the sequence. -/
theorem SliceCauchy.eventually_germ {f W : ℕ → D → E} (initial : SliceCauchy ax m f v)
    (same : ∀ᶠ i in atTop, ∀ x, θ x = v → W i =ᶠ[𝓝 x] f i) :
    SliceCauchy ax m W v := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp same
  let V := fun i => if N ≤ i then W i else f i
  have aux : SliceCauchy ax m V v := by
    apply initial.germ
    intro i x hx
    by_cases hi : N ≤ i
    · simpa only [V,if_pos hi] using hN i hi x hx
    · simp only [V,if_neg hi,EventuallyEq.rfl]
  intro ε hε
  obtain ⟨M,hM⟩ := aux ε hε
  refine ⟨max N M,fun i hi j hj => ?_⟩
  obtain ⟨in₀,im⟩ := max_le_iff.mp hi
  obtain ⟨jn,jm⟩ := max_le_iff.mp hj
  simpa only [V,if_pos in₀,if_pos jn] using hM i im j jm

end Cusp.StripNorm

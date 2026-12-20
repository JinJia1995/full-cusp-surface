import BranchData
import ConeBase

/-!
# A common time for the modified reference

The spatial order m+2 in the local Cauchy input can be higher than
the order N+2 used by the comparison. This distinction allows one
time derivative of every reference jet needed below. All constants
for the reference are chosen before the entrance time, the cutoff
and the particular old solution. The actual solution is used only
on the intersection of its interval with the reference interval.
-/
namespace Cusp.Reg.Region
open Entry Chain Strip Set Filter
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N m : ℕ} {e : κ → D} {t : κ}
  {o : ℝ → D} {L : Point n →L[ℝ] D} {M : ℝ}
  {R : Region e t o L E K N M} {τ b : ℝ} {f U V : D → E}

def window (R : Region e t o L E K N M) (τ b : ℝ) (h : τ ≤ b) :
    Region e t o L E K N M := { R with start := τ, stop := b, times := h }

variable [DecidableEq κ] [Fintype κ]

/-- The transition uses a convex set H containing the replacement
state. At points with cutoff one the old state may be in a different
set J. A neighborhood with cutoff zero costs no old derivative. -/
structure Outer (R : Region e t o L E K N M) (m : ℕ) (B : ℝ)
    (p : E) (τ : ℝ) (χ : D → ℝ) (v : D → E) : Prop where
  cutoff : ContDiff ℝ ∞ χ
  smooth : ContDiff ℝ ∞ v
  values : ∀ z ∈ Icc R.lo R.up, χ (o τ + L z) ∈ Icc (0:ℝ) 1
  range : ∃ H J : Set E, Convex ℝ H ∧ p ∈ H ∧
    (∀ q ∈ H ∪ J, Metric.closedBall q (2*R.gap) ⊆ R.sys.W) ∧
    (∀ z ∈ Icc R.lo R.up, χ (o τ + L z) = 1 → v (o τ + L z) ∈ J) ∧
    (∀ z ∈ Icc R.lo R.up, χ (o τ + L z) ≠ 0 → χ (o τ + L z) ≠ 1 → v (o τ + L z) ∈ H)
  multiplier : ∀ z ∈ Icc R.lo R.up, ∀ α ∈ Cell.spatialWords t (m+2),
    ‖mixed e α χ (o τ + L z)‖ ≤ B
  old : ∀ z ∈ Icc R.lo R.up, χ =ᶠ[𝓝 (o τ + L z)] 0 ∨
    ∀ α ∈ Cell.spatialWords t (m+2), ‖mixed e α v (o τ + L z)‖ ≤ B

/-- The bound is fixed before choosing the coefficient budget or
the entrance time. The second conclusion retains the higher order. -/
theorem initialRoom_of_outer (e : κ → D) (t : κ) (p : E) {B : ℝ}
    (hB : 0 ≤ B) (hm : N ≤ m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : ℝ} (R : Region e t o L E K N M),
      A + 2*R.gap ≤ R.sys.L → ∀ (τ : ℝ) (χ : D → ℝ) (v : D → E),
      R.Outer m B p τ χ v →
      (R.window τ τ le_rfl).InitialRoom (modify χ p v) ∧
      ∀ z ∈ Icc R.lo R.up, ∀ α ∈ Cell.spatialWords t (m+2),
        ‖mixed e α (modify χ p v) (o τ + L z)‖ ≤ A := by
  obtain ⟨A,hA,ctrl⟩ := modify_bound e t m p hB
  refine ⟨A,hA,?_⟩
  intro M R hL τ χ v h
  have high (z) (hz : z ∈ Icc R.lo R.up) :=
    ctrl χ v h.cutoff h.smooth (o τ + L z) (h.multiplier z hz) (h.old z hz)
  refine ⟨⟨?_,?_⟩,high⟩
  · intro z hz
    obtain ⟨H,J,conv,hp,room,tail,trans⟩ := h.range
    apply room
    change modify χ p v (o τ + L z) ∈ H ∪ J
    by_cases h₀ : χ (o τ + L z) = 0
    · rw [modify_zero p v h₀]
      exact Or.inl hp
    by_cases h₁ : χ (o τ + L z) = 1
    · rw [modify_one p v h₁]
      exact Or.inr (tail z hz h₁)
    exact Or.inl (modify_mem conv hp (trans z hz h₀ h₁) (h.values z hz))
  · intro z hz α ha
    obtain ⟨hlen,hsp⟩ := Cell.mem_spatialWords.mp ha
    have hα : α ∈ Cell.spatialWords t (m+2) := Cell.mem_spatialWords.mpr ⟨by omega,hsp⟩
    exact (add_le_add (high z hz α hα) (le_refl (2*R.gap))).trans hL

/-- Single-solution local input for the fixed compact state range and
the fixed cell. No difference of solutions or continuation is assumed.
The derivative bound concerns time variation along the physical slice. -/
def UniformCauchy (R : Region e t o L E K N M) (m : ℕ) (k : Fin (n+1)) : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ T C : ℝ, ∃ hT : 0 < T, 0 ≤ C ∧
    ∀ (τ : ℝ) (f : D → E), ContDiff ℝ ∞ f →
    (∀ z ∈ Icc R.lo R.up, f (o τ + L z) ∈ R.sys.W) →
    (∀ z ∈ Icc R.lo R.up, ∀ α ∈ Cell.spatialWords t (m+2),
      ‖mixed e α f (o τ + L z)‖ ≤ A) →
    Cone.Transverse R.lo R.up o L k τ τ f f →
    ∃ V : D → E, (R.window τ (τ+T) (le_add_of_nonneg_right hT.le)).Cauchy f V ∧
      Cone.Transverse R.lo R.up o L k τ (τ+T) V V ∧
      ∀ s ∈ Icc τ (τ+T), ∀ z : Icc R.lo R.up, ∀ α ∈ Cell.spatialWords t (N+2),
        ‖directional e t (mixed e α V) (liftCell R.lo R.up o L s z)‖ ≤ C

/-- A single bound on time derivatives preserves both reference
margins on the shorter interval. The identity of the initial spatial
jets is deduced from identity of the data on the slice. -/
theorem reference_of_rate {C : ℝ} {hb : τ ≤ b}
    (sol : (R.window τ b hb).Cauchy f V) (hf : ContDiff ℝ ∞ f)
    (span : ∀ j, j ≠ t → ∃ w, L w = e j)
    (room : (R.window τ τ le_rfl).InitialRoom f)
    (hC : 0 ≤ C) (short : b ≤ τ + R.gap/(C+1))
    (rate : ∀ s ∈ Icc τ b, ∀ z : Icc R.lo R.up, ∀ α ∈ Cell.spatialWords t (N+2),
      ‖directional e t (mixed e α V) (liftCell R.lo R.up o L s z)‖ ≤ C) :
    (R.window τ b hb).Reference V := by
  let X := liftCell R.lo R.up o L
  have control (s) (hs : s ∈ Icc τ b) (z : Icc R.lo R.up)
      (α) (ha : α ∈ Cell.spatialWords t (N+2)) :
      ‖mixed e α V (X s z) - mixed e α f (o τ + L z.val)‖ ≤ R.gap := by
    have eq : mixed e α V (X τ z) = mixed e α f (o τ + L z.val) :=
      slice_words_Icc span sol.smooth hf R.chart.widths sol.trace α
        (Cell.mem_spatialWords.mp ha).2 z.val z.property
    rw [← eq]
    have step (r : ℝ) : HasDerivAt (fun u => mixed e α V (X u z))
        (directional e t (mixed e α V) (X r z)) r :=
      ((contDiff_infty_iff_fderiv.mp (Composition.smooth e α sol.smooth)).1
        (X r z)).hasFDerivAt.comp_hasDerivAt r ((R.chart.time r).add_const (L z.val))
    have he := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun u => mixed e α V (X u z))
      (f' := fun u => directional e t (mixed e α V) (X u z))
      (fun r _ => (step r).hasDerivWithinAt)
      (fun r hr => rate r (Ico_subset_Icc_self hr) z α ha) s hs
    have hle := (le_div_iff₀ (show 0 < C+1 by positivity)).mp
      (show s - τ ≤ R.gap/(C+1) by linarith only [hs.2,short])
    exact he.trans (by nlinarith only [hs.1,hle])
  constructor
  · intro s hs z
    have hm : ([] : List κ) ∈ Cell.spatialWords t (N+2) :=
      Cell.mem_spatialWords.mpr ⟨Nat.zero_le _,by simp⟩
    have h : dist (V (X s z)) (f (o τ + L z.val)) ≤ R.gap := by
      rw [dist_eq_norm]
      exact control s hs z [] hm
    exact (Metric.closedBall_subset_closedBall' (show R.gap +
      dist (V (X s z)) (f (o τ + L z.val)) ≤ 2*R.gap by
        linarith only [h])).trans (room.margin z.val z.property)
  · intro s hs z α ha ht
    have hm : α ∈ Cell.spatialWords t (N+2) := Cell.mem_spatialWords.mpr ⟨ha,ht⟩
    have h := (norm_sub_norm_le _ _).trans (control s hs z α hm)
    have h₀ : ‖mixed e α f (o τ + L z.val)‖ + 2*R.gap ≤ R.sys.L :=
      room.ref z.val z.property α hm
    change ‖mixed e α V (X s z)‖ + R.gap ≤ R.sys.L
    linarith only [h,h₀]

omit [DecidableEq κ] [Fintype κ] in
/-- Intersect with the interval of any actual Cauchy solution. -/
theorem meet_reference {χ : D → ℝ} {u v : D → E} {p : E}
    {a : ℝ} {ha : τ ≤ a} {hb : τ ≤ b}
    (sol : (R.window τ a ha).Cauchy (modify χ p v) V)
    (ref : (R.window τ a ha).Reference V)
    (actual : (R.window τ b hb).Cauchy (modify χ p u) U) :
    (R.window τ (min b a) (le_min hb ha)).Restart χ p u v U V := by
  have h (s) (hs : s ∈ Icc τ (min b a)) : s ∈ Icc τ a :=
    ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
  refine ⟨⟨actual.smooth,?_,actual.trace⟩,⟨sol.smooth,?_,sol.trace⟩,⟨?_,?_⟩⟩
  · intro s hs
    exact actual.solves s ⟨hs.1,hs.2.trans (min_le_left b a)⟩
  · exact fun s hs => sol.solves s (h s hs)
  · exact fun s hs => ref.margin s (h s hs)
  · exact fun s hs => ref.ref s (h s hs)

set_option maxHeartbeats 1200000 in
/-- The initial bound A is chosen before the system budget. The
reference time ρ is independent of the entrance time and of both
solutions. A common positive interval follows for any actual local
solution, without a uniform time claim for that solution. -/
theorem uniform_modified (k : Fin (n+1)) (e : κ → D) (t : κ) (p : E) {B : ℝ}
    (hB : 0 ≤ B) (hm : N ≤ m) (span : ∀ j, j ≠ t → ∃ w, L w = e j) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : ℝ} (R : Region e t o L E K N M),
      A + 2*R.gap ≤ R.sys.L → R.UniformCauchy m k →
      ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ∀ (τ : ℝ) (χ : D → ℝ) (v : D → E),
      R.Outer m B p τ χ v →
      Cone.Transverse R.lo R.up o L k τ τ (modify χ p v) (modify χ p v) →
      ∃ V : D → E,
        (R.window τ (τ+ρ) (le_add_of_nonneg_right hρ.le)).Cauchy (modify χ p v) V ∧
        (R.window τ (τ+ρ) (le_add_of_nonneg_right hρ.le)).Reference V ∧
        Cone.Transverse R.lo R.up o L k τ (τ+ρ) V V ∧
        ∀ (u : D → E) (b : ℝ) (hb : τ < b) (U : D → E),
        (R.window τ b hb.le).Cauchy (modify χ p u) U →
        (R.window τ (min b (τ+ρ)) (le_min hb.le (le_add_of_nonneg_right hρ.le))).Restart
          χ p u v U V := by
  obtain ⟨A,hA,init⟩ := initialRoom_of_outer (K := K) (o := o) (L := L) e t p hB hm
  refine ⟨A,hA,?_⟩
  intro M R budget solve
  obtain ⟨T,C,hT,hC,start⟩ := solve A hA
  let ρ := min T (R.gap/(C+1))
  have hρ : 0 < ρ := lt_min hT (div_pos R.pos (by positivity))
  refine ⟨ρ,hρ,?_⟩
  intro τ χ v data per
  obtain ⟨room,high⟩ := init R budget τ χ v data
  have range (z) (hz : z ∈ Icc R.lo R.up) : modify χ p v (o τ + L z) ∈ R.sys.W :=
    room.margin z hz (Metric.mem_closedBall_self (mul_nonneg (by norm_num) R.pos.le))
  have hf := modify_smooth p data.cutoff data.smooth
  obtain ⟨V,sol,periodic,rate⟩ := start τ (modify χ p v) hf range high per
  have end_le : τ + ρ ≤ τ + T := add_le_add le_rfl (min_le_left _ _)
  have shortened : (R.window τ (τ+ρ) (le_add_of_nonneg_right hρ.le)).Cauchy
      (modify χ p v) V :=
    ⟨sol.smooth,fun s hs => sol.solves s ⟨hs.1,hs.2.trans end_le⟩,sol.trace⟩
  have ref := reference_of_rate shortened hf span room hC
    (add_le_add le_rfl (min_le_right _ _))
    (fun s hs => rate s ⟨hs.1,hs.2.trans end_le⟩)
  exact ⟨V,shortened,ref,fun s hs => periodic s ⟨hs.1,hs.2.trans end_le⟩,
    fun _ _ _ _ actual => meet_reference shortened ref actual⟩

end
end Cusp.Reg.Region

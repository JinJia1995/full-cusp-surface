import MHDFourCusp.PressureTracePrefix

/-!
# The absolute position of the terminal graph

The pressure coordinates determine a longitudinal position, not just
its label derivatives. Along a fixed label the time derivative is the
second component of the value equation. Compactness of the state range
bounds it uniformly before the last slice.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open Top (Cell)
open scoped ContDiff

variable {b : Box} {q : Chart} {c Y t : ℝ} {K W : Set Q} {z : Space}

theorem position_deriv (h : Smooth q (event t z)) :
    HasDerivAt (fun s => q.Φ (event s z))
      (ValueRate.rhs (symbols q.e) (state q (event t z))).2 t := by
  have hd : HasDerivAt (fun s => event s z) (PressureEnergy.vec .t) t := by
    simpa only [one_smul] using
      ((hasDerivAt_id' t).smul_const (PressureEnergy.vec .t)).add_const (Cartesian.spatial 2 z)
  have he : step none q.Φ (event t z) =
      (ValueRate.rhs (symbols q.e) (state q (event t z))).2 := h.values.2.self_of_nhds
  rw [← he]
  exact (h.graph.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd

namespace Until
variable (w : Until b q c Y)
include w

theorem position_rate (hr : NormalRows.Region (symbols q.e) K W)
    (hk : ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, state q (event t x) ∈ K) :
    ∃ (X : Cell b → ℝ) (C : ℝ), 0 ≤ C ∧ Continuous X ∧
      TendstoUniformly (fun t (x : Cell b) => q.Φ (event t x)) X (𝓝[<] b.stop) ∧
        ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, ‖X x - q.Φ (event t x)‖ ≤ C * (b.stop - t) := by
  let V := fun z : Q => (ValueRate.rhs (symbols q.e) z).2
  have hc : ContinuousOn V K := fun z hz =>
    (ValueRate.rhs_smooth (hr.smooth z (hr.inside hz))).continuousAt.snd.continuousWithinAt
  obtain ⟨B,hB⟩ := hr.compact.exists_bound_of_continuousOn hc
  let C := max 0 B
  let F := fun t (x : Cell b) => q.Φ (event t x)
  have hm : ∀ t ∈ Ico b.start b.stop, ∀ s ∈ Icc b.start t, ∀ x,
      ‖F t x - F s x‖ ≤ C * (t-s) := by
    intro t ht s hs x
    let f := fun v => F v x
    have hd (v) (hv : v ∈ Icc s t) :
        HasDerivAt f (V (state q (event v x))) v :=
      position_deriv (w.smooth ⟨hs.1.trans hv.1, hv.2.trans_lt ht.2⟩ x)
    have hu (v) (hv : v ∈ Icc s t) : ‖deriv f v‖ ≤ C := by
      rw [(hd v hv).deriv]
      exact (hB _ (hk v ⟨hs.1.trans hv.1,hv.2.trans_lt ht.2⟩ x)).trans (le_max_right _ _)
    have he := (convex_Icc (𝕜 := ℝ) s t).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (hd v hv).differentiableAt) hu (left_mem_Icc.mpr hs.2)
      (right_mem_Icc.mpr hs.2)
    rwa [Real.norm_eq_abs (t-s),abs_of_nonneg (sub_nonneg.mpr hs.2)] at he
  obtain ⟨X,hX,he⟩ := StripNorm.uniform_trace (F := F) («ω» := fun s => C * s)
    w.before (continuous_const.mul continuous_id) (mul_zero C) hm
  refine ⟨X,C,le_max_left _ _,hX.continuous ?_,hX,he⟩
  filter_upwards [Ico_mem_nhdsLT w.before] with v hv
  exact continuous_iff_continuousAt.mpr fun z =>
    (w.smooth hv z).graph.continuousAt.comp
      (f := fun z : Cell b => event v z)
      (Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)).continuousAt

theorem position (hr : NormalRows.Region (symbols q.e) K W)
    (hk : ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, state q (event t x) ∈ K) :
    ∃ X : Cell b → ℝ, Continuous X ∧
      TendstoUniformly (fun t (x : Cell b) => q.Φ (event t x)) X (𝓝[<] b.stop) := by
  obtain ⟨X,_,_,hx,ht,_⟩ := w.position_rate hr hk
  exact ⟨X,hx,ht⟩

end Until
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end

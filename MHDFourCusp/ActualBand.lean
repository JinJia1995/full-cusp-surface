import MHDFourCusp.HigherMixed
import MHDFourCusp.EdgeRegularity

/-!
# The label rectangle of the actual plane solution

A unit label interval on either side of the final label is contained in
the principal strip. Only the bounds at order zero and the regularity
of noncentral edges are needed here.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open MHD MHD.Linearized MHD.PlaneEquations PlaneRays Terminal Set Filter Topology
open scoped ContDiff

variable {ε η D r : ℝ} {C t a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {b : ℝ} {q : Point}

namespace Ready
variable (h : Ready ε η D r C T U t a x)
include h

theorem in_principal (hb : b ∈ interval (a i) 1) : |b| ≤ 18 := by
  obtain ⟨_,_,ha,_⟩ := h.central_positions i
  have h₀ := abs_le.mp (first_label_bound i)
  apply abs_le.mpr
  constructor <;> linarith only [ha.1,ha.2,h₀.1,h₀.2,hb.1,hb.2,h.small]

theorem attained_in (hq : q ∈ region ((timingData i).time ε-η) (t i) (a i) 1) :
    Attained T U i q.1 q.2 :=
  h.formation.attained i _ _ ⟨(by norm_num : (0:ℝ) ≤ 73).trans
    ((h.formation.late i).trans hq.1.1),hq.1.2⟩ (h.in_principal hq.2)

theorem edges (i : Family) : Edges i U ((timingData i).time ε-η) (t i) (a i) 1 := by
  intro y hy hne m
  obtain ⟨B,_,hb⟩ := h.edge_bound (h.in_principal hy) hne m
  refine ⟨B,?_⟩
  intro s hs j hj
  have ht := hb s ⟨(by norm_num : (0:ℝ) < 73).trans_le
    ((h.formation.late i).trans hs.1),hs.2⟩ j m le_rfl
  rw [WeakEstimate.chart_time] at ht
  rw [waveJet,weak_eq hj]
  exact ht

theorem band (i : Family) : ∃ K, Band i U K ((timingData i).time ε-η) (t i) (a i) 1 := by
  obtain ⟨K,B,c⟩ := h.control
  have e := c.estimate _ _ h.formation.regular (fun y => (h.tops.horizon_bound y).le)
  refine ⟨K,h.formation.start i,zero_lt_one,c.compact,c.oblique,
    fun _ hq => e.bg.physical _ (h.attained_in hq).below,
    fun _ hq => e.bg.smooth _ (h.attained_in hq).below,
    fun _ hq => e.bg.states _ (h.attained_in hq).below,
    fun _ hq => (h.attained_in hq).characteristic,?_,?_,B,c.cost.le,?_⟩
  · intro q hq
    exact (h.attained_in hq).travel.near.mono fun _ hz => hz.smooth
  · intro q hq
    have k := h.attained_in hq
    have he := e.bg.jacobian i k.below
    rw [k.inverse] at he
    exact (Real.exp_pos _).trans_eq he.symm
  · intro q hq
    have k := h.attained_in hq
    have he := (e.late _ k.below ((h.formation.late i).trans hq.1.1)).strip i
    unfold Bootstrap.q at he
    rw [k.inverse] at he
    have bound (j : Mixed.Row) := he (h.in_principal hq.2) j 0 0 (by decide)
    have hv : B*ε ≤ B := mul_le_of_le_one_right c.cost.le e.small
    have hw : B*ε^3 ≤ B :=
      mul_le_of_le_one_right c.cost.le (pow_le_one₀ e.pos.le e.small)
    refine raw_iff.mpr ⟨?_,?_,?_⟩
    · exact (bound .spacing).trans (mul_one B).le
    · exact (bound .amplitude).trans hv
    · intro j _ m hm
      obtain rfl := Nat.eq_zero_of_le_zero hm
      exact (bound (.weak j)).trans hw

theorem position_bound (i : Family) :
    ∃ B, ∀ q ∈ region ((timingData i).time ε-η) (t i) (a i) (1/2), |X U i q| ≤ B := by
  refine ⟨18+2*t i,?_⟩
  intro q hq
  have hy := interval_mono (show (1:ℝ)/2 ≤ 1 by norm_num) hq.2
  have k := h.attained_in (i := i) (q := q) ⟨hq.1,hy⟩
  have bg := h.formation.background
  have hb := (bg.event_cone i k.below (left_mem_Icc.mpr k.below.1)).2
  change |PlaneFlow.ray (PlaneRays.speed U i) (q.1,X U i q) 0-X U i q| ≤ 2*(q.1-0) at hb
  rw [(bg.velocity i).initial k.below] at hb
  change |α U i (q.1,X U i q) - X U i q| ≤ _ at hb
  rw [k.inverse] at hb
  have hh := abs_sub_le (X U i q) q.2 0
  rw [sub_zero,sub_zero,abs_sub_comm (X U i q) q.2] at hh
  linarith only [hh,hb,h.in_principal hy,hq.1.2]

end Ready
end MHDFourCusp.Regional
end

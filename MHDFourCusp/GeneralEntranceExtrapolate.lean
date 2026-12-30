import MHDFourCusp.GeneralEntranceTaylor

/-!
# The central contact error at the old label of an actual sample
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryExtrapolate) "Σ₁" => Sample c i B J N k n

theorem remaining (s : Σ₁) : 0 < s.t-s.u := sub_pos.mpr s.old.1.2

theorem old_center (s : Σ₁) (hl : s.l = 0) :
    |s.a₀-s.a| ≤ 2*movement B J*s.ε^2*(s.t-s.u) := by
  have h := (s.ready.locate s.time s.label.le s.θ).2.2.1.trans
    (s.accurate.drift s.pos s.time)
  change |s.m-s.l| ≤ _ at h
  rw [hl,sub_zero] at h
  apply (s.ready.inlet.original_distance s.old).trans
  have eq := mul_le_mul_of_nonneg_left (add_le_add_left h (s.ε^2*(s.t-s.u)))
    s.ready.inlet.movement_pos.le
  change movement B J * (|s.m| + _) ≤ _
  rw [add_comm |s.m|]
  refine eq.trans_eq ?_
  ring

theorem old_taylor_bounds (s : Σ₁) {v y : ℝ} (ht : v ∈ Ico (s.t-s.w) s.t)
    (hy : |y-s.a| ≤ s.w) (hs : s.t-v ≤ s.ε) :
    let f := extrapolate s.t (spacing s.ray)
    DifferentiableAt ℝ f (v,y) ∧ |Commuted.L f (v,y)| ≤ 2*B ∧
      |Mixed.time f (v,y)| ≤ B*s.ε^2 := by
  intro f
  have p := s.ready.inlet
  obtain ⟨_,_,att,_,mix,_⟩ := p.band.strip v ht y hy
  have sm : ContDiffAt ℝ ∞ (spacing s.ray) (v,y) := Commuted.D_smooth (0,1) att.travel.smooth
  have l : |Commuted.L (spacing s.ray) (v,y)| ≤ B := by
    exact (show |Commuted.L (spacing s.ray) (v,y)| ≤ B*1 from
      mix .spacing 1 0 p.order).trans (mul_one _).le
  have lt : |Commuted.L (Mixed.time (spacing s.ray)) (v,y)| ≤ B*s.ε :=
    mix .spacingTime 1 0 p.order
  have tt : |Mixed.time (Mixed.time (spacing s.ray)) (v,y)| ≤ B*s.ε :=
    mix .spacingTime 0 1 p.order
  have a : |s.t-v| ≤ s.ε := by rwa [abs_of_pos (sub_pos.mpr ht.2)]
  obtain ⟨diff,la,ti⟩ := extrapolate_deriv sm s.t
  refine ⟨diff,?_,?_⟩
  · rw [la]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h₁ : |s.t-v| * |Commuted.L (Mixed.time (spacing s.ray)) (v,y)| ≤ B :=
      (mul_le_of_le_one_left (abs_nonneg _) (a.trans s.unit)).trans
        (lt.trans (mul_le_of_le_one_right p.price.le s.unit))
    exact (add_le_add l h₁).trans_eq (two_mul _).symm
  · rw [ti,abs_mul]
    exact (mul_le_mul a tt (abs_nonneg _) s.pos.le).trans_eq (by ring)

def centerCharge (B J : ℝ) := 2*B*(2*movement B J)+B

theorem old_taylor (s : Σ₁) (hl : s.l = 0) (hs : s.t-s.u ≤ s.ε)
    (small : 2*movement B J*s.ε^2 ≤ 1) :
    |extrapolate s.t (spacing s.ray) (s.u,s.a₀)| ≤ centerCharge B J*s.ε^2*(s.t-s.u) := by
  have price := s.old_center hl
  have shift := price.trans (mul_le_of_le_one_left s.remaining.le small)
  have width : s.t-s.u ≤ s.w := (sub_le_comm.mp s.time.1.le).trans s.ready.inlet.radius.2
  have trace : Tendsto (fun v => extrapolate s.t (spacing s.ray) (v,s.a))
      (𝓝[<] s.t) (𝓝 0) := by
    obtain ⟨_,_,h,_⟩ := s.ready.inlet.tip.data
    refine affine_trace (D := B*s.ε) h.vanishes ?_
    filter_upwards [Ico_mem_nhdsLT (sub_lt_self s.t (s.remaining.trans_le width))] with v hv
    have h₀ := s.ready.inlet.band.strip _ hv s.a (by simpa using s.remaining.le.trans width)
    exact h₀.2.2.2.2.1 .spacingTime 0 0 (Nat.zero_le N)
  have ht : s.u ∈ Ico (s.t-(s.t-s.u)) s.t := ⟨by simp,s.old.1.2⟩
  have h := compare_tip (L := 2*B) (M := B*s.ε^2) ht shift (fun v hv _ hy =>
    s.old_taylor_bounds ⟨(sub_le_sub_left width _).trans hv.1,hv.2⟩ (hy.trans width)
      ((sub_le_comm.mp hv.1).trans hs)) trace
  rw [sub_zero] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left price
    (mul_nonneg (by norm_num) s.ready.inlet.price.le)) le_rfl).trans_eq (by unfold centerCharge; ring))

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.remaining
#print axioms MHDFourCusp.MHD.General.Entry.Sample.old_center
#print axioms MHDFourCusp.MHD.General.Entry.Sample.old_taylor_bounds
#print axioms MHDFourCusp.MHD.General.Entry.Sample.old_taylor

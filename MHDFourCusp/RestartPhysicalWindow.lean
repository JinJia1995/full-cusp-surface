import MHDFourCusp.RestartCompactWindow
import MHDFourCusp.RestartPeriodicCenter
import MHDFourCusp.PressureRestartEndpoint

/-! A restart uses the open set of actual Cartesian points where the
normal pressure derivative is positive and the tilted branch is regular.
The physical field is the same across all pressure charts. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open FullBoundary (Development world_nhds)
open CartesianEnergy (perturbedProblem)
open PressureRows (Eigen pressureX input jetAt label)
open PressureEnergy (Box event)
open scoped ContDiff Topology

def RestartGood {ε : ℝ} {ξ : PressureEnergy.Space → State}
    (u : Development (perturbedProblem ε ξ)) (e : Eigen) (κ L R : ℝ) : Set Point :=
  {p | p ∈ u.dom ∧ 0 < Cartesian.time 2 p ∧ Cartesian.longitudinal 2 p ∈ Ioo L R ∧
    0 < pressureX e.ℓ (jetAt u.sol p) ∧ dist (input e.ℓ (jetAt u.sol p)) (MHD.rest,0) < 2*κ}

theorem restartGood_open {ε : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {e : Eigen} {κ L R : ℝ} :
    IsOpen (RestartGood u e κ L R) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨hDom,ht,hx,hpX,hI⟩ := hp
  have hU := (u.smooth p hDom).contDiffAt (world_nhds ht)
  have hJet : ContinuousAt (jetAt u.sol) p :=
    hU.continuousAt.prodMk_nhds (hU.fderiv_right (m := 0) (by simp)).continuousAt
  have hP := (PressureRows.pressureX_continuous e.ℓ).continuousAt.comp (f := jetAt u.sol) hJet
  have hQ := (PressureRows.input_continuous hpX.ne').comp (f := jetAt u.sol) hJet
  filter_upwards [u.nhds_of_pos hDom ht,
    continuousAt_const.eventually_lt (Cartesian.time 2).continuous.continuousAt ht,
    (Cartesian.longitudinal 2).continuous.continuousAt (Ioo_mem_nhds hx.1 hx.2),
    continuousAt_const.eventually_lt hP hpX,(hQ.dist continuousAt_const).eventually_lt continuousAt_const hI]
    with q hq hqt hqx hqp hqi
  exact ⟨hq,hqt,hqx,hqp,hqi⟩

theorem atLong_event (t x : ℝ) (z : PressureEnergy.Space) :
    PressureRows.Chart.atLong (event t z) x = FullAtlas.event t x (fun j => z j.succ) := by
  rw [PressureRows.Chart.atLong,space_event,
    show label (FullAtlas.event t (z 0) (fun j => z j.succ)) = z 0 from FullAtlas.long_event _ _ _]
  change FullAtlas.event t (z 0) (fun j => z j.succ)+(x-z 0) • Cartesian.e (some 0) =
    FullAtlas.event t x (fun j => z j.succ)
  rw [sub_smul]
  unfold FullAtlas.event
  abel

theorem deriv_long {u : Divergence.Field} {e : Eigen} {z : Point} {x : ℝ}
    (h : DifferentiableAt ℝ u (PressureRows.Chart.atLong z x)) :
    deriv (fun a => e.ℓ (u (PressureRows.Chart.atLong z a))) x =
      pressureX e.ℓ (jetAt u (PressureRows.Chart.atLong z x)) := by
  have hAt : HasDerivAt (PressureRows.Chart.atLong z) PressureRows.db x := by
    unfold PressureRows.Chart.atLong
    simpa only [one_smul,zero_add] using
      ((hasDerivAt_const x z).add (((hasDerivAt_id x).sub_const (label z)).smul_const PressureRows.db))
  have hh := h.hasFDerivAt.comp_hasDerivAt x hAt
  have hhh := e.ℓ.hasFDerivAt.comp_hasDerivAt x hh
  exact hhh.deriv

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.restartGood_open
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.deriv_long

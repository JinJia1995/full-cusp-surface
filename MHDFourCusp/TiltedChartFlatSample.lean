import MHDFourCusp.TiltedChartFlatEntry
import MHDFourCusp.EntranceCellRatio

/-!
# Flat entrance tests from actual pressure samples

The pressure field is the periodic representative on the incoming
cell. The longitudinal floor and the transverse derivatives are read
at the very same samples. The time rate passes from the original
pressure inverse by agreement of germs at the entrance.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection dy)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top.Joint.Fiber (FlatEntrance transverse_from_samples)
open ClockVariation

/-- The constants in the conclusion do not depend on the reference,
the perturbed development, or the width of the chosen subcell. -/
theorem flat_entrance (i : Family) (ρ L : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r R F ζ δ κ M K : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
      {U : PlaneRays.Profile} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)} {b : Box},
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d →
      EntranceStrip N q ρ u d w t → PlaneGap ε 1 R ρ L U τ a x i w →
      260 ≤ q → δ ≤ ρ/4 → Fits ε (τ i) δ b →
      Cell q ρ L κ M K b u w → Rates ε ρ K τ i (actualChart u w ρ t) →
      FlatEntrance u (chart u w ρ) b.lo b.hi b.start i ε (floor i / 2) (max 1 K) := by
  obtain ⟨S,B,hreg⟩ := Regional.controlled
  have flat : ∀ᶠ ε in 𝓝[>] (0:ℝ), L*ε < (fixedSelection i).r :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using (fixedSelection i).radius))
  have sides := transverse_from_samples (Sample.ε (i := i) (ρ := ρ) (L := L) (B := B))
    (fun c j => PressureRows.D (dy j) c.f.J c.target) (fun j => Sample.J_side j)
  filter_upwards [hreg,flat,sides] with ε hctrl hf hside
  obtain ⟨A,fee,side⟩ := hside
  intro D r R F ζ δ κ M K N q p₀ P C τ a x T U d ξ u w t b h g hg hq hw fit cell hr
  have ht : b.start ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    exact ⟨by linarith only [fit.start,h.time.short],b.time.trans_lt fit.stop⟩
  have point (z) (hz : z ∈ Icc b.lo b.hi) :=
    cell.points b.start (left_mem_Icc.mpr b.time) z hz
  have data (z) (hz : z ∈ Icc b.lo b.hi) :
      floor i / 2 * ε^51 ≤ (chart u w ρ).J (PressureEnergy.event b.start z) ∧
      (∀ j, |PressureRows.D (dy j) (chart u w ρ).J (PressureEnergy.event b.start z)| ≤ A*ε^106) ∧
      |PressureRows.D Divergence.dt (chart u w ρ).J (PressureEnergy.event b.start z) +
        ε*i.k| ≤ K*ε^2 := by
    have hp := point z hz
    have hl := inner_label g.size.1 (abs_le.mp ((fit.labels hz).trans hw))
    rw [space_event] at hp ⊢
    let c : Sample i ρ L B :=
      ⟨ε,D,r,R,F,ζ,N,q,p₀,P,C,τ,a,x,T,U,d,ξ,u,w,t,b.start,z 0,fun j => z j.succ,
        h,g,hg,hq,⟨S,hctrl⟩,ht,hl,hp.smooth,hp.gap,hf⟩
    refine ⟨c.spacing_lower,side c rfl,?_⟩
    have eq := spacing_germ (u := u) t ht hl (fun j => z j.succ)
    rw [PressureRows.D,eq.fderiv_eq (𝕜 := ℝ)]
    exact (hr.labels b.start ht _ _ hl).1
  refine FlatEntrance.of_sides ?_ fee (fun z hz => (point z hz).smooth)
    (fun z hz => (point z hz).germ) (fun z hz => (data z hz).1)
    (fun z hz => (data z hz).2.1) (fun z hz => (data z hz).2.2)
  intro j
  simp [fit.left,fit.right]

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.flat_entrance

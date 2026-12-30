import MHDFourCusp.RestartPhysicalWindow

/-! The pressure root is genuinely smooth at every selected label.
Monotonicity in the local physical interval makes the periodic selection
agree with the same germ as the inverse function theorem. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open FullBoundary (Development world_nhds)
open CartesianEnergy (perturbedProblem)
open PressureRows (Eigen pressureX input jetAt label)
open PressureRows.Chart (atLong intervalRoot intervalPosition)
open scoped ContDiff Topology

theorem atLong_continuous : Continuous (fun a : Point × ℝ => atLong a.1 a.2) := by
  exact continuous_fst.add ((continuous_snd.sub (label.continuous.comp continuous_fst)).smul continuous_const)

theorem restart_press_mono {ε : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {e : Eigen} {κ L R a b : ℝ} {z : Point}
    (h : ∀ x ∈ Icc a b, atLong z x ∈ RestartGood u e κ L R) :
    ContinuousOn (fun x => e.ℓ (physical u (atLong z x))) (Icc a b) ∧
      StrictMonoOn (fun x => e.ℓ (physical u (atLong z x))) (Icc a b) := by
  have hAt : Continuous (atLong z) := atLong_continuous.comp (continuous_const.prodMk continuous_id)
  have hDiff (x : ℝ) (hx : x ∈ Icc a b) :
      DifferentiableAt ℝ (physical u) (atLong z x) := by
    obtain ⟨hd,ht,_,_,_⟩ := h x hx
    exact (((u.smooth _ hd).contDiffAt (world_nhds ht)).congr_of_eventuallyEq (physical_germ u hd ht)).differentiableAt le_rfl
  have hc : ContinuousOn (fun x => e.ℓ (physical u (atLong z x))) (Icc a b) := by
    intro x hx
    exact ((e.ℓ.continuous.continuousAt.comp (f := physical u) (hDiff x hx).continuousAt).comp
      (f := atLong z) hAt.continuousAt).continuousWithinAt
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_⟩
  intro x hx
  rw [interior_Icc] at hx
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨hd,ht,_,hp,_⟩ := h x hx'
  rw [deriv_long (e := e) (hDiff x hx'),EntranceCell.jet_germ (physical_germ u hd ht)]
  exact hp

theorem restart_press_unique_near {ε : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {e : Eigen} {κ L R r c : ℝ} {z : Point}
    {X : Divergence.Scalar} (hX : Continuous X)
    (h : ∀ x ∈ Icc (X z-r) (X z+r), atLong z x ∈ RestartGood u e κ L R) :
    ∀ᶠ w in 𝓝 z, ∀ x y,
      intervalRoot (physical u) e c (fun v => X v-r) (fun v => X v+r) w x →
      intervalRoot (physical u) e c (fun v => X v-r) (fun v => X v+r) w y → x = y := by
  let G := RestartGood u e κ L R
  have hGood : ∀ d ∈ Icc (-r) r, ∀ᶠ p : Point × ℝ in 𝓝 (z,d), atLong p.1 (X p.1+p.2) ∈ G := by
    intro d hd
    have hc : Continuous (fun p : Point × ℝ => atLong p.1 (X p.1+p.2)) :=
      atLong_continuous.comp
        (continuous_fst.prodMk ((hX.comp continuous_fst).add continuous_snd))
    have hzd : atLong z (X z+d) ∈ G :=
      h _ ⟨by linarith only [hd.1],by linarith only [hd.2]⟩
    exact hc.continuousAt.eventually (restartGood_open.mem_nhds hzd)
  have hAll : ∀ᶠ p : Point in 𝓝 z, ∀ d ∈ Icc (-r) r, atLong p (X p+d) ∈ G :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (p : Point) d => atLong p (X p+d) ∈ G) hGood
  filter_upwards [hAll] with p hp
  apply PressureRows.Chart.intervalRoot_unique
  refine (restart_press_mono (u := u) (e := e) (κ := κ) (L := L) (R := R) ?_).2
  intro x hx
  have hx' : x-X p ∈ Icc (-r) r := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  simpa only [show X p+(x-X p)=x by ring] using hp (x-X p) hx'

theorem restart_press_smooth {ε : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {e : Eigen} {i : Family}
    {κ H L R r c : ℝ} {z : Point} {X : Divergence.Scalar}
    (hSpec : Radius i κ H) (he : 0 < ε) (heq : e = branch i ε)
    (hX : Continuous X)
    (h : ∀ x ∈ Icc (X z-r) (X z+r), atLong z x ∈ RestartGood u e κ L R)
    {x : ℝ} (hx : intervalRoot (physical u) e c (fun v => X v-r) (fun v => X v+r) z x)
    (hSmooth : ContDiffAt ℝ ∞ u.sol (atLong z x)) :
    let k := PressureRows.Chart.mk (physical u)
      (intervalPosition (physical u) e c (fun v => X v-r) (fun v => X v+r)) e
    Smooth k z ∧ k.graph z ∈ u.dom ∧ k.u =ᶠ[𝓝 (k.graph z)] u.sol := by
  let p := atLong z x
  obtain ⟨hD,ht,_,hp,hI⟩ := h x (Ioo_subset_Icc_self hx.1)
  have hG := physical_germ u hD ht
  have hPhys : ContDiffAt ℝ ∞ (physical u) p := hSmooth.congr_of_eventuallyEq hG
  have hJet : jetAt (physical u) p = jetAt u.sol p := EntranceCell.jet_germ hG
  have hP : 0 < pressureX e.ℓ (jetAt (physical u) p) := by rw [hJet]; exact hp
  have hIn : dist (input e.ℓ (jetAt (physical u) p)) (MHD.rest,0) < 2*κ := by rw [hJet]; exact hI
  have hReg : ∀ᶠ v in 𝓝 (input e.ℓ (jetAt (physical u) p)), e.Regular v := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hIn)] with v hv
    rw [heq]
    exact ((hSpec.spectral (Metric.mem_ball.mp hv).le).scale he).regular
  have hSol : ∀ᶠ q in 𝓝 p, Divergence.SolvesAt u.sol q := by
    filter_upwards [u.nhds_of_pos hD ht,
      (isOpen_lt continuous_const (Cartesian.time 2).continuous).mem_nhds ht] with q hq hqt
    refine ⟨u.safe hq,?_⟩
    rw [MHD.residual_split]
    exact u.solves q hq hqt
  obtain ⟨φ,hPatch,hφ⟩ := PressureRows.Chart.patch_of_smooth (n := ∞) e c (by decide)
    hPhys (EntranceCell.solves_germ hG hSol) hP hReg
  have hz := PressureRows.Chart.forward_atLong_of_root hx
  have hK := PressureRows.Chart.intervalPosition_patch_germ
    (hX.sub continuous_const).continuousAt (hX.add continuous_const).continuousAt hx hPatch
    (restart_press_unique_near hX h)
  let φChart := PressureRows.Chart.mk (physical u) φ e
  intro k
  have hSame : SameChartGerm φChart k z := ⟨rfl,hK,EventuallyEq.rfl⟩
  have hpz : φChart.graph z = p := by
    change (PressureRows.Chart.mk (physical u) φ e).graph z = p
    rw [← hz]
    exact hPatch.center
  have hArgs : φChart.args z = input e.ℓ (jetAt (physical u) p) := by
    rw [← hz]
    exact hPatch.args_eq (hPhys.differentiableAt (by simp)) hP.ne'
  have hSpec' : Spectral e (φChart.args z) := by
    rw [hArgs]
    have hh : Spectral (branch i ε) (input e.ℓ (jetAt (physical u) p)) :=
      (hSpec.spectral hIn.le).scale he
    rwa [← heq] at hh
  refine ⟨hSame.smooth ⟨hz ▸ hPatch.valid,?_,hz ▸ hφ,hSpec'.speed,hSpec'.vector⟩,?_⟩
  · rwa [hpz]
  · rw [hSame.graph.eq_of_nhds,hpz]
    exact ⟨hD,hG⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.restart_press_unique_near
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.restart_press_smooth

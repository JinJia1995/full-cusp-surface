import MHDFourCusp.TiltedRestart27PatchLimit

/-!
# A local limit for physical solutions with general data and state centers
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary
open PressureWord (jet)
open scoped ContDiff

theorem local_limit {P : ℕ → Problem 2 State} {d : ∀ i, Development (P i)}
    {V₀ : State} {c : ℝ} {K : ℕ} (hK : 2 ≤ K) {z : Point} {δ H : ℝ} (hd : 0 < δ) (hH : 0 ≤ H)
    (reg : ∀ᶠ i in along, ∀ p ∈ Metric.ball z δ, p ∈ (d i).dom ∧
      ContDiffAt ℝ ∞ (d i).sol p ∧ (d i).sol p ∈ Metric.closedBall V₀ c ∧
      ∀ α : PressureWord.Word, α.length ≤ K+1 → ‖jet α (d i).sol p‖ ≤ H) :
    let f := fun i => (d i).sol
    let u := value f
    (∀ᶠ i in along, z ∈ (d i).dom) ∧ u z ∈ Metric.closedBall V₀ c ∧
    ContDiffAt ℝ (↑K : WithTop ℕ∞) u z ∧ Tendsto (fun i => f i z) along (𝓝 (u z)) ∧
    Tendsto (fun i => fderiv ℝ (f i) z) along (𝓝 (fderiv ℝ u z)) ∧
    ∀ α : PressureWord.Word, α.length ≤ K →
      Tendsto (fun i => jet α (f i) z) along (𝓝 (jet α u z)) := by
  intro f u
  have member := Metric.mem_ball_self (x := z) hd
  have here := reg.mono fun i hi => hi z member
  have nb := Metric.ball_mem_nhds z hd
  have cv := convex_ball z δ
  obtain ⟨smooth,words⟩ := words_regular (f := f) (n := K) hH cv
    (reg.mono fun i hi x hx => ⟨(hi x hx).2.1,(hi x hx).2.2.2⟩)
  have regular : ContDiffAt ℝ (↑K : WithTop ℕ∞) u z := by simpa using smooth.contDiffAt nb
  have all := words z (mem_interior_iff_mem_nhds.mpr nb)
  have valueLim : Tendsto (fun i => f i z) along (𝓝 (u z)) := all [] (by simp)
  have range := Metric.isClosed_closedBall.mem_of_tendsto valueLim
    (here.mono fun i hi => hi.2.2.1)
  refine ⟨here.mono (fun i hi => hi.1),range,regular,valueLim,?_,all⟩
  have der := (words_derivative (f := f) hH cv
    (reg.mono fun i hi y hy => ⟨(hi y hy).2.1,fun α hα => (hi y hy).2.2.2 α (by omega)⟩)
    z member).1
  rw [(der.hasFDerivAt nb).fderiv]
  exact bounded (fun i => fderiv ℝ (f i)) z
    (here.mono fun i hi => one_bound hH hi.2.1 (fun α hα => hi.2.2.2 α (by omega)))

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.local_limit

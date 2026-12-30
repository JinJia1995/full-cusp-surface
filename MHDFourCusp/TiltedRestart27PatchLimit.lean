import MHDFourCusp.TiltedRestart27CapLimit
import MHDFourCusp.TiltedRestart27HighLimit

/-!
# Passing to the same limit on a physical ball

At a positive time in the added cap the approximating domains need
only contain the ball for a filter-large set of indices. Derivative
convergence is at the actual Cartesian point, with no change of
origin or second choice of subsequence.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary
open PressureWord (jet)
open scoped ContDiff

variable {ε c : ℝ} {ξ : ℕ → Space → State}
  {d : ∀ i : ℕ, Development (perturbedProblem ε (ξ i))}

theorem equation_eventually {f : ℕ → Divergence.Field} {u : Divergence.Field} {z : Point}
    (hs : u z ∈ Ω)
    (hv : Tendsto (fun i => f i z) along (𝓝 (u z)))
    (hd : Tendsto (fun i => fderiv ℝ (f i) z) along (𝓝 (fderiv ℝ u z)))
    (eq : ∀ᶠ i in along, Cartesian.equation longitudinal transverse (f i) z) :
    Cartesian.equation longitudinal transverse u z := by
  have derivative (j : Cartesian.Index 2) :=
    ((ContinuousLinearMap.apply ℝ State (Cartesian.e j)).continuous.tendsto _).comp hd
  have mult : Continuous (fun w : (State →L[ℝ] State) × State => w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have prod (j : Fin 3) := (mult.tendsto _).comp
    (((symbol_smooth j hs).continuousAt.tendsto.comp hv).prodMk_nhds (derivative (some j)))
  have lim := ((derivative none).add (prod 0)).add ((prod 1).add (prod 2))
  simp only [Cartesian.equation,Fin.sum_univ_two,longitudinal,transverse] at eq ⊢
  refine tendsto_nhds_unique lim ?_
  exact tendsto_const_nhds.congr' (eq.mono fun _ hi => hi.symm)

theorem patch_limit_order {K : ℕ} (hK : 2 ≤ K) {z : Point} {δ H : ℝ} (hd : 0 < δ) (hH : 0 ≤ H)
    (reg : ∀ᶠ i in along, ∀ p ∈ Metric.ball z δ, p ∈ (d i).dom ∧
      ContDiffAt ℝ ∞ (d i).sol p ∧ (d i).sol p ∈ Metric.closedBall rest c ∧
      ∀ α : PressureWord.Word, α.length ≤ K+1 → ‖jet α (d i).sol p‖ ≤ H) :
    let f := fun i => (d i).sol
    let u := value f
    (∀ᶠ i in along, z ∈ (d i).dom) ∧ u z ∈ Metric.closedBall rest c ∧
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

theorem patch_limit {z : Point} {δ H : ℝ} (hd : 0 < δ) (hH : 0 ≤ H)
    (reg : ∀ᶠ i in along, ∀ p ∈ Metric.ball z δ, p ∈ (d i).dom ∧
      ContDiffAt ℝ ∞ (d i).sol p ∧ (d i).sol p ∈ Metric.closedBall rest c ∧
      ∀ α : PressureWord.Word, α.length ≤ 12 → ‖jet α (d i).sol p‖ ≤ H) :
    let f := fun i => (d i).sol
    let u := value f
    (∀ᶠ i in along, z ∈ (d i).dom) ∧ u z ∈ Metric.closedBall rest c ∧
    ContDiffAt ℝ 11 u z ∧ Tendsto (fun i => f i z) along (𝓝 (u z)) ∧
    Tendsto (fun i => fderiv ℝ (f i) z) along (𝓝 (fderiv ℝ u z)) ∧
    ∀ α : PressureWord.Word, α.length ≤ 11 →
      Tendsto (fun i => jet α (f i) z) along (𝓝 (jet α u z)) :=
  patch_limit_order (K := 11) (by decide) hd hH reg

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.patch_limit
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.patch_limit_order

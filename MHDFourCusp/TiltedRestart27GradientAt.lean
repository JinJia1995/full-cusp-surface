import MHDFourCusp.TiltedRestart27GradientGiven

/-!
# Two-sided incoming gradient estimate on the limiting solution

For every pre-contact time the moving physical center is a true
maximizer of the pressure derivative on the common column. Its
selection is made from the centers of the same approximating
solutions, keeping the full derivative convergence there.
-/
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 11500
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology Regional RegularCost FullBoundary
open FullAtlas (event)
open FullCover (Angles)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

theorem gradient_at (b : Budget) (i : Family) {k c : ℝ} (hk : 0 < k) (M : ℝ)
    (ball : Ball c) :
    ∃ l H V : ℝ, 0 < l ∧ 0 < H ∧ 0 < V ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {η : Space → State} {ξ : ℕ → Space → State}
      {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {v : Development (perturbedProblem ε η)}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ a x : ℝ} {z : Angles},
      0 < t₀ → t₀ < a →
      (∀ j, ∃ (q₀ : Chart) (p u : Strip.Point 2) (ρ κ c' A : ℝ),
        0 < ρ ∧ p 0 = -ρ ∧ u 0 = ρ ∧
        (∀ g : Fin 2, p g.succ = 0) ∧ (∀ g : Fin 2, u g.succ = 2*Real.pi) ∧
        Source (d j) q₀ t₀ ε c' k A p u ∧ q₀.e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc p u, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) ∧
        Nonempty (CenteredPencil (d j) q₀ t₀ i ε κ b p u (S j) (Y j))) →
      Tendsto (fun j => t₀+S j z) along (𝓝 a) →
      Tendsto (fun j => label (Y j z)) along (𝓝 x) →
      let w := coreWidth i k b.Δ*ε^6
      (∀ t ∈ Ioo t₀ a, ∀ y, |y-x| ≤ w/64 →
        Tendsto (fun j => fderiv ℝ (d j).sol (event t y z)) along
          (𝓝 (fderiv ℝ v.sol (event t y z)))) →
      ∃ C : ℕ → ℝ → ℝ,
        (∀ j, ∃ (q₀ : Chart) (p u : Strip.Point 2) (ρ κ c' A : ℝ),
          0 < ρ ∧ p 0 = -ρ ∧ u 0 = ρ ∧
          (∀ g : Fin 2, p g.succ = 0) ∧ (∀ g : Fin 2, u g.succ = 2*Real.pi) ∧
          Source (d j) q₀ t₀ ε c' k A p u ∧ q₀.e = (fixedEigen i).scaled ε ∧
          (∀ y : Icc p u, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) ∧
          ∃ h : CenteredPencil (d j) q₀ t₀ i ε κ b p u (S j) (Y j),
          ∀ t ∈ Ico t₀ (t₀+S j z), ∃ m, Tube.Minimizes (h.spacingAt z t) ρ m ∧
            C j t = h.longitudeAt z t m) ∧
        let xc := value C
        Tendsto xc (𝓝[<] a) (𝓝 x) ∧
        ∀ t ∈ Ioo t₀ a,
          let P := fun y => D db v.sol (event t y z)
          let e := ((fixedEigen i).scaled ε).ℓ
          Tendsto (fun j => C j t) along (𝓝 (xc t)) ∧
          Tendsto (fun j => fderiv ℝ (d j).sol (event t (C j t) z)) along
            (𝓝 (fderiv ℝ v.sol (event t (xc t) z))) ∧
          |xc t-x| ≤ V*(a-t) ∧ |xc t-x| ≤ w/256 ∧
          ∀ y, |y-x| ≤ w/64 →
            let scale := ε*(a-t)+|y-xc t|^((2:ℝ)/3)
            e (P y) ≤ e (P (xc t)) ∧ l*ε/scale ≤ ‖P y‖ ∧ ‖P y‖ ≤ H*ε/scale := by
  obtain ⟨l,H,V,hl,hH,hV,smooth⟩ := gradient_given b i hk M ball
  refine ⟨l,H,V,hl,hH,hV,?_⟩
  filter_upwards [smooth] with ε get
  intro η ξ d v S Y t₀ a x z start late tests tlim xlim w fixed
  choose q p u ρ κ c' A pos left right lo up src row init nh using tests
  let h := fun j => Classical.choice (nh j)
  obtain ⟨m,centers,paid⟩ := get (v := v) h start late
    (ρ := ρ) (c' := c') (A := A)
    (fun j => ⟨pos j,left j,right j,lo j,up j,src j,row j,init j⟩) tlim xlim fixed
  exact ⟨fun j t => (h j).longitudeAt z t (m j t),fun j =>
    ⟨q j,p j,u j,ρ j,κ j,c' j,A j,pos j,left j,right j,lo j,up j,src j,row j,init j,h j,
      fun t ht => ⟨m j t,centers j t ht,rfl⟩⟩,paid⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.gradient_at

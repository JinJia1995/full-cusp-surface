import MHDFourCusp.FormationHigher
import MHDFourCusp.TiltedRestart27Combine

/-!
# Select one pencil per approximation and recover an incoming cusp

The given pencils need not be periodic as a choice of trials.
All conclusions concern the true development on the physical
columns of the formation region.
-/
set_option autoImplicit false
set_option maxHeartbeats 9800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (slab open_sub_closed)
open PressureWord.Top.Joint.Fiber.Lifted (row)
open PressureWord.Top.Joint (clockFactor fastFactor clockFactor_pos)
open PressureWord.Sobolev (poleMatrix)
open FullAtlas (event)
open CubeTrace (signedRealCubeRoot)
open Regional RegularCost

theorem incoming {n : ℕ} (hn : 1 ≤ n) (b : Budget) (i : Family) {k c : ℝ} (hk : 0 < k) (M : ℝ) (ball : Ball c) :
    ∃ A H K L₀ H' V : ℝ, 0 < A ∧ 0 < H ∧ 0 < K ∧ 0 < L₀ ∧ 0 < H' ∧ 0 < V ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {P₀ : Problem 2 State} {v : Development P₀}
      {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ τ x : ℝ} {T X₀ : Angles → ℝ},
      0 < t₀ →
      (∃ cap ≥ (0:ℝ), ∀ j, ∃ (q₀ : Chart) (l u : Strip.Point 2) (ρ κ c' A' low hi : ℝ),
        0 < ρ ∧ l 0 = -ρ ∧ u 0 = ρ ∧
        (∀ a : Fin 2, l a.succ = 0) ∧ (∀ a : Fin 2, u a.succ = 2*Real.pi) ∧
        Source (d j) q₀ t₀ ε c' k A' l u ∧ q₀.e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc l u, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) ∧
        0 < low ∧ hi ≤ 2*ε^50 ∧ ContactGraph (d j) q₀ t₀ κ low hi (S j) (Y j) ∧
        (∃ h : CenteredPencil (d j) q₀ t₀ i ε κ b l u (S j) (Y j),
          ∀ z, let t := h.trial z
               PressureWord.Top.Joint.Cut.HighField l u t.q t.F ε t.T (n+7) cap) ∧
        (∀ y z, |label (Y j y)-label (Y j z)| ≤ ‖y-z‖) ∧
        (∀ y z, |S j y-S j z| ≤ ‖y-z‖)) →
      (∀ j, let t := fun z => t₀+S j z
            let p' := fun z => label (Y j z)
            ContDiff ℝ 11 t ∧ ContDiff ℝ 11 p' ∧
            ∀ z n, n ≤ 11 →
              ‖iteratedFDeriv ℝ n (fun y => t y-τ) z‖ ≤ ε^16 ∧
              ‖iteratedFDeriv ℝ n (fun y => p' y-x) z‖ ≤ ε^16) →
      ContDiff ℝ 10 T →
      (∀ z, t₀+ε^50/2 ≤ T z ∧ Tendsto (fun j => t₀+S j z) along (𝓝 (T z)) ∧
        Tendsto (fun j => label (Y j z)) along (𝓝 (X₀ z)) ∧
        ∀ y, |y-X₀ z| ≤ coreWidth i k b.Δ*ε^6/32/2 → ∀ t ∈ Ioo t₀ (T z),
          let p := event t y z
          p ∈ v.dom ∧ ContDiffAt ℝ 11 v.sol p ∧
          Tendsto (fun j => (d j).sol p) along (𝓝 (v.sol p)) ∧
          Tendsto (fun j => fderiv ℝ (d j).sol p) along (𝓝 (fderiv ℝ v.sol p))) →
      IncomingOrder n v i b k M ε A H K L₀ H' V t₀ T X₀ := by
  obtain ⟨A,H,K,L₀,H',V,hA,hH,hK,hL₀,hH',hV,make⟩ := incoming_given b i hk M ball
  refine ⟨A,H,K,L₀,H',V,hA,hH,hK,hL₀,hH',hV,?_⟩
  filter_upwards [make,higher_limit b i M hn] with ε chart upgrade
  intro P₀ v ξ d S Y t₀ τ x T X₀ start support prices st facts
  obtain ⟨cap,hcap,stages⟩ := support
  choose q l u ρ κ c' A' low hi pay using stages
  choose h high using fun j => (pay j).2.2.2.2.2.2.2.2.2.2.2.1
  refine upgrade cap hcap (ρ := ρ) (τ := τ) h hk start ?_ high
    (fun j z m hm => ((prices j).2.2 z m hm).1) (fun j => (prices j).1)
    (fun z => (facts z).1) (fun z => (facts z).2.1) st ?_
  · intro j
    obtain ⟨rad,left,right,lo,up,_⟩ := pay j
    exact ⟨rad,left,right,lo,up⟩
  refine chart (v := v) (T := T) (X₀ := X₀) (x := x) (τ := τ) (A' := A') (ρ := ρ) (c' := c')
    h start ?_ (fun j => (prices j).2.2) (fun j => (prices j).1) (fun z => (facts z).1)
    (fun z => (facts z).2.1) (fun z => (facts z).2.2.1) ?_ st
  · intro j
    obtain ⟨rad,left,right,lo,up,src,row,init,_⟩ := pay j
    exact ⟨rad,left,right,lo,up,src,row,init⟩
  intro z y hy t ht
  have eq : coreWidth i k b.Δ*ε^6/32/2 = coreWidth i k b.Δ*ε^6/64 := by ring
  obtain ⟨mem,reg,lf,ld⟩ := (facts z).2.2.2 y (eq.symm ▸ hy) t ht
  exact ⟨mem,reg.differentiableAt (by decide),lf,ld⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.incoming

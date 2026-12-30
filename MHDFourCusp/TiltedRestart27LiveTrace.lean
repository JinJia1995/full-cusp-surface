import MHDFourCusp.TiltedRestart27Endpoint
import MHDFourCusp.TiltedRestart27Pole

/-!
# Uniform physical prices on the incoming column

All estimates use the very same supporting pencil, selected angular
representative, profile label, terminal trace and absolute time.
-/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label D db)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)
open CubeTrace (signedRealCubeRoot)
open scoped ContDiff

theorem Budget.signed_columns (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ A H K L : ℝ, 0 < A ∧ 0 < H ∧ 0 < K ∧ 0 < L ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c B : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      Source u q₀ t₀ ε c k B a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z : Angles, let τ := t₀+T z
      let X := label (Y z)
      let e := (fixedEigen i).scaled ε
      let β := deriv (deriv ((h.sheet z).G ∘ line (h.center z))) 0 / 6
      β ∈ Icc (k/6) ((w.B₀+2)/6) ∧
      ∃ v : Q, ‖v‖ ≤ w.B₀+2 ∧ v.2.1.1 = 0 ∧
        dist (pressureArgs v) (MHD.rest,0) ≤ ε^5+M*ε ∧ ‖v.2.2.1‖ ≤ (w.B₀+1)*ε ∧
        let R := ε • (fixedEigen i).vector (pressureArgs v)
        (e.ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
        ∀ x, |x-X| < coreWidth i k w.Δ*ε^6 →
          (∀ t ∈ Ico t₀ τ, 1 ≤ poleCost (tubeLow i k) (tubeHigh i w) L ε (τ-t) (x-X) *
            e.ℓ (D db u.sol (event t x z))) ∧
          (∀ s ∈ Ico t₀ τ, ∀ t ∈ Ico t₀ τ,
            ‖u.sol (event s x z)-u.sol (event t x z)‖^3 ≤ K*|s-t|) ∧
          Tendsto (fun t => u.sol (event t x z)) (𝓝[<] τ) (𝓝 (physicalTrace u τ z x)) ∧
          ‖physicalTrace u τ z x - v.1 -
            ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (x-X)) • R‖ ≤
            A*ε*|x-X|^(2/3:ℝ) := by
  obtain ⟨A,H,hA,hH,trace⟩ := w.columns_packed i hk M
  obtain ⟨K,hK,modulus⟩ := w.core_modulus i hk M
  obtain ⟨L,hL,pole⟩ := w.core_pole i hk M
  refine ⟨A,H,K,L,hA,hH,hK,hL,?_⟩
  filter_upwards [trace,modulus,pole] with ε profile speed high
  intro ξ u q₀ a b t₀ κ r c B T Y h start hr left right src row init z τ X e β
  obtain ⟨_,lo,up,v,size,space,close,res,_,bounds,_,all⟩ :=
    profile h (fun _ => rfl) hr left right src row init z
  rw [row] at bounds
  refine ⟨⟨lo,up⟩,v,size,space,close,res,bounds,?_⟩
  intro x near
  have large := near.trans_le
    (mul_le_mul_of_nonneg_right (coreWidth_le i hk w.hΔ) (by positivity))
  obtain ⟨_,lim,formula⟩ := all x large
  refine ⟨fun t ht => high h start hr left right src row init z t ht x near,?_,lim,formula⟩
  intro s hs t ht
  simpa only [sub_self,abs_zero,add_zero] using
    speed h start hr left right src row init z s hs t ht x near x near

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.signed_columns

import MHDFourCusp.TiltedContactProfile
import MHDFourCusp.GeneralPencilTrace

/-!
# Profile, terminal jet, and physical trace on one common column
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label)

open CubeTrace (signedRealCubeRoot)

theorem Budget.columns_packed_at (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∃ K H : ℝ, 0 < K ∧ 0 < H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ →
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
        {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
        (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
        (∀ j, P.period j = 2*Real.pi) → 0 < r → a 0 = -r → b 0 = r →
        Source u q₀ t₀ ε c k A a b → q₀.e = e₀.scaled ε →
        (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U₀,0) ≤ M*ε) →
        ∀ z : Angles, let y := h.center z
        let β := deriv (deriv ((h.sheet z).G ∘ line y)) 0 / 6
        let τ := t₀ + T z
        let X := label (Y z)
        deriv ((h.sheet z).G ∘ line y) 0 = 0 ∧ k/6 ≤ β ∧ β ≤ (w.B₀+2)/6 ∧
        ∃ v : Q, ‖v‖ ≤ w.B₀+2 ∧ v.2.1.1 = 0 ∧
          dist (pressureArgs v) (U₀,0) ≤ ε^5+M*ε ∧ ‖v.2.2.1‖ ≤ (w.B₀+1)*ε ∧
          Tendsto (fun s => state (h.trial z).q ((h.trial z).F (atLabel s y)))
            (𝓝[<] (T z)) (𝓝 v) ∧
          let R := ε • e₀.vector (pressureArgs v)
        (q₀.e.ℓ R = 1 ∧ ε ≤ ‖e₀.ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
        Tendsto (fun s => u.sol (physicalRay (h.sheet z).q (h.sheet z).F y s))
          (𝓝[<] (T z)) (𝓝 v.1) ∧
        ∀ x, |x-X| < columnWidth k w.Δ*ε^6 →
          (∀ t ∈ Ico 0 τ, event t x z ∈ u.dom) ∧
          Tendsto (fun t => u.sol (event t x z)) (𝓝[<] τ) (𝓝 (physicalTrace u τ z x)) ∧
          ‖physicalTrace u τ z x - v.1 -
            ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (x-X)) • R‖ ≤
            K*ε*|x-X|^(2/3:ℝ) := by
  obtain ⟨K,H,hK,hH,profile⟩ := w.trace_uniform_at i hk M hR₀ hH₀
  refine ⟨K,H,hK,hH,?_⟩
  filter_upwards [profile,w.last_derivatives i hk,w.packed_bound i] with ε make jets bound e₀ U₀ branch
  intro P u q₀ a b t₀ κ r c A T Y h per hr left right src row init z y β τ X
  obtain ⟨X₀,Z,R,A₀,tr⟩ := (h.sheet z).dynamics.cusp
  have eq : X = X₀ y := h.limit_label z tr
  have width : w.Δ*ε^2 ≤ r := (h.trial z).right.trans_eq right
  have profile' := make branch (h.trial z) hr left right src (h.trial_last z) (h.trial_trace z tr)
    row init y (h.zero z) (center_speed (h.phase z))
  rw [h.trial_time z] at profile'
  obtain ⟨zero,lo,hi,_,low,high,formula⟩ := profile'
  obtain ⟨cubic,vector,_⟩ := tr.contact y (h.zero z)
  have norm : q₀.e.ℓ (R y) = 1 := by
    rw [← (h.sheet z).row]
    exact cubic.2.1
  have vec : ε • e₀.vector (pressureArgs (Z y)) = R y := by
    rw [vector,(h.sheet z).row,row]
    rfl
  have trace := h.trial_trace z tr
  obtain ⟨_,_,_,paid,_⟩ := jets (h.trial z) src (h.trial_last z) trace
  have close : dist (pressureArgs (Z y)) (U₀,0) ≤ ε^5+M*ε :=
    (dist_triangle _ (q₀.args (atLabel t₀ y)) _).trans
      (add_le_add (paid y).2.2.2.2.2.1 (init y))
  have size : ‖Z y‖ ≤ w.B₀+2 := by
    apply le_of_tendsto (trace.packed.tendsto_at y).norm
    filter_upwards [Ico_mem_nhdsLT (h.trial z).pos] with s hs using
      bound (h.trial z) s hs y [] (by simp)
  have lim := trace.packed.tendsto_at y
  rw [h.trial_time] at lim
  refine ⟨zero,lo,hi,Z y,size,(tr.spacing y).trans (h.zero z),close,(paid y).2.2.2.2.1,lim,?_⟩
  dsimp only
  rw [vec]
  refine ⟨⟨norm,low,high⟩,?_,?_⟩
  · rw [← h.stop z]
    exact tr.stateLimit y
  intro x hx
  rw [eq] at hx ⊢
  obtain ⟨near,lim,error⟩ := formula x (hx.trans_le (columnWidth_le hk w.hΔ width))
  obtain ⟨mem,endpt,value⟩ := trace_at_angle per
    (y := fun j => y.val j.succ) (z := z) (h.phase z) near lim
  refine ⟨mem,?_,?_⟩
  · rw [show physicalTrace u τ z x = _ from value]
    exact endpt
  · rw [show physicalTrace u τ z x = _ from value]
    exact error

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.columns_packed_at

import MHDFourCusp.TiltedMovingParameters

/-!
# One and the same pair of constants in the two normal limits

The strength of the signed cube-root trace is the actual derivative
of the packet in the pressure direction. The curvature is read from
that packet's second normal derivative. No limiting representative
is selected independently of the incoming physical field.
-/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 9300
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)
open CubeTrace (signedRealCubeRoot)
open scoped ContDiff

theorem Budget.constants (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ K H : ℝ, 0 < K ∧ 0 < H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {ξ : PressureEnergy.Space → State}
        {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
        {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
        (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
        0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
        (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
        Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
        (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
        ∀ z : Angles,
        let τ := t₀+T z
        let X := label (Y z)
        let U := (h.terminalState z).1
        let β := h.betaStar z
        let F := h.FStar z
        k/6 ≤ β ∧ β ≤ (w.B₀+2)/6 ∧
        F = q₀.e.vector (pressureArgs (h.terminalState z)) ∧
        q₀.e.ℓ F = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖F‖ ∧ ‖F‖ ≤ H*ε ∧
        ∀ x, |x-X| < columnWidth k w.Δ*ε^6 →
          (∀ t ∈ Ico 0 τ, event t x z ∈ u.dom) ∧
          Tendsto (fun t => u.sol (event t x z)) (𝓝[<] τ) (𝓝 (physicalTrace u τ z x)) ∧
          ‖physicalTrace u τ z x - U -
            ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (x-X)) • F‖ ≤
            K*ε*|x-X|^(2/3:ℝ) := by
  obtain ⟨K,H,hK,hH,profile⟩ := w.trace_uniform i hk M
  refine ⟨K,H,hK,hH,?_⟩
  filter_upwards [profile,w.identify i hk] with ε make identify
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row init z τ X U β F
  let y := h.center z
  obtain ⟨X₀,Z,R,D,tr⟩ := (h.sheet z).dynamics.cusp
  have eq : X = X₀ y := h.limit_label z tr
  have width : w.Δ*ε^2 ≤ r := (h.trial z).right.trans_eq right
  have trial := h.trial_trace z tr
  have profile' := make (h.trial z) hr left right src (h.trial_last z) trial
    row init y (h.zero z) (center_speed (h.phase z))
  rw [h.trial_time z] at profile'
  obtain ⟨zero,lower,upper,_,low,high,formula⟩ := profile'
  obtain ⟨cubic,vector,_⟩ := tr.contact y (h.zero z)
  have norm : q₀.e.ℓ (R y) = 1 := by
    rw [← (h.sheet z).row]
    exact cubic.2.1
  have read : h.terminalState z = Z y := (h.terminal_matches started z (h.phase z) trial).2.1
  obtain ⟨bend,col⟩ := identify h started hr left right lo up src z
  have vec : F = R y := by
    unfold F
    rw [col,read,vector,(h.sheet z).row]
    rfl
  have cost : k/6 ≤ β ∧ β ≤ (w.B₀+2)/6 := by
    unfold β
    rw [bend]
    exact ⟨lower,upper⟩
  refine ⟨cost.1,cost.2,col,?_,?_,?_,?_⟩
  · rw [vec]; exact norm
  · rw [vec]; exact low
  · rw [vec]; exact high
  intro x hx
  rw [eq] at hx ⊢
  obtain ⟨near,lim,error⟩ := formula x (hx.trans_le (columnWidth_le hk w.hΔ width))
  obtain ⟨mem,endpt,value⟩ := trace_at_angle (fun _ => rfl)
    (y := fun j => y.val j.succ) (z := z) (h.phase z) near lim
  refine ⟨mem,?_,?_⟩
  · rw [show physicalTrace u τ z x = _ from value]
    exact endpt
  · unfold U β
    rw [show physicalTrace u τ z x = _ from value,vec,read,bend]
    exact error

#print axioms Budget.constants
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

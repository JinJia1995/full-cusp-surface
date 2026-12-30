import MHDFourCusp.TiltedContactColumn

/-!
# The quantitative signed profile on the specified physical torus

All data in the coefficient, the compression and the state trace are
taken at the anchor of the selected support. The relative time is
converted to physical time before taking any vertical limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9500
set_option synthInstance.maxHeartbeats 180000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label)
open Collar (fixedEigen)
open CubeTrace (signedRealCubeRoot)

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {a b : Strip.Point 2} {i : Family} {t₀ ε κ : ℝ} {w : Budget}
  {T : Angles → ℝ} {Y : Angles → Point}

theorem CenteredPencil.trial_time
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y) (z : Angles) :
    (h.trial z).T = T z := (h.time z).symm.trans (h.stop z)

theorem CenteredPencil.trial_last
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y) (z : Angles) :
    LastSpacing i ε 0 (h.trial z).T
      (fun s (y : Icc a b) => (h.trial z).q.J ((h.trial z).F (atLabel s y)))
      (h.sheet z).m (h.sheet z).G := by
  rw [← h.time z,← h.chart z,← h.map z]
  exact (h.sheet z).last

theorem CenteredPencil.trial_trace
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y) (z : Angles)
    {X A : Icc a b → ℝ} {Z : Icc a b → Q} {R : Icc a b → State}
    (tr : DomainTrace u (h.sheet z).q (h.sheet z).F (h.sheet z).T (h.sheet z).G X Z R A) :
    DomainTrace u (h.trial z).q (h.trial z).F (h.trial z).T (h.sheet z).G X Z R A := by
  rw [← h.time z,← h.chart z,← h.map z]
  exact tr

/-- Radius in the physical x coordinate. -/
def columnWidth (k Δ : ℝ) := k/6*(Δ/2)^3

theorem columnWidth_pos {k Δ : ℝ} (hk : 0 < k) (hd : 0 < Δ) :
    0 < columnWidth k Δ := by unfold columnWidth; positivity

theorem columnWidth_le {k Δ r : ℝ} (hk : 0 < k) (hd : 0 < Δ)
    (hr : Δ*ε^2 ≤ r) : columnWidth k Δ*ε^6 ≤ k/6*(r/2)^3 := by
  calc
    _ = k/6*(Δ*ε^2/2)^3 := by unfold columnWidth; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hr (by norm_num)) 3)
      (by positivity)

/-- The two-sided physical trace at the chosen angle, and the full
earlier column. Here β is the second label derivative of the actual
terminal spacing divided by six. -/
theorem Budget.columns_packed (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ K H : ℝ, 0 < K ∧ 0 < H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
        {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
        (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
        (∀ j, P.period j = 2*Real.pi) → 0 < r → a 0 = -r → b 0 = r →
        Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
        (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
        ∀ z : Angles, let y := h.center z
        let β := deriv (deriv ((h.sheet z).G ∘ line y)) 0 / 6
        let τ := t₀ + T z
        let X := label (Y z)
        deriv ((h.sheet z).G ∘ line y) 0 = 0 ∧ k/6 ≤ β ∧ β ≤ (w.B₀+2)/6 ∧
        ∃ v : Q, ‖v‖ ≤ w.B₀+2 ∧ v.2.1.1 = 0 ∧
          dist (pressureArgs v) (MHD.rest,0) ≤ ε^5+M*ε ∧ ‖v.2.2.1‖ ≤ (w.B₀+1)*ε ∧
          Tendsto (fun s => state (h.trial z).q ((h.trial z).F (atLabel s y)))
            (𝓝[<] (T z)) (𝓝 v) ∧
          let R := ε • (fixedEigen i).vector (pressureArgs v)
        (q₀.e.ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
        Tendsto (fun s => u.sol (physicalRay (h.sheet z).q (h.sheet z).F y s))
          (𝓝[<] (T z)) (𝓝 v.1) ∧
        ∀ x, |x-X| < columnWidth k w.Δ*ε^6 →
          (∀ t ∈ Ico 0 τ, event t x z ∈ u.dom) ∧
          Tendsto (fun t => u.sol (event t x z)) (𝓝[<] τ) (𝓝 (physicalTrace u τ z x)) ∧
          ‖physicalTrace u τ z x - v.1 -
            ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (x-X)) • R‖ ≤
            K*ε*|x-X|^(2/3:ℝ) := by
  obtain ⟨K,H,hK,hH,profile⟩ := w.trace_uniform i hk M
  refine ⟨K,H,hK,hH,?_⟩
  filter_upwards [profile,w.last_derivatives i hk,w.packed_bound i] with ε make jets bound
  intro P u q₀ a b t₀ κ r c A T Y h per hr left right src row init z y β τ X
  obtain ⟨X₀,Z,R,A₀,tr⟩ := (h.sheet z).dynamics.cusp
  have eq : X = X₀ y := h.limit_label z tr
  have width : w.Δ*ε^2 ≤ r := (h.trial z).right.trans_eq right
  have profile' := make (h.trial z) hr left right src (h.trial_last z) (h.trial_trace z tr)
    row init y (h.zero z) (center_speed (h.phase z))
  rw [h.trial_time z] at profile'
  obtain ⟨zero,lo,hi,_,low,high,formula⟩ := profile'
  obtain ⟨cubic,vector,_⟩ := tr.contact y (h.zero z)
  have norm : q₀.e.ℓ (R y) = 1 := by
    rw [← (h.sheet z).row]
    exact cubic.2.1
  have vec : ε • (fixedEigen i).vector (pressureArgs (Z y)) = R y := by
    rw [vector,(h.sheet z).row,row]
    rfl
  have trace := h.trial_trace z tr
  obtain ⟨_,_,_,paid,_⟩ := jets (h.trial z) src (h.trial_last z) trace
  have close : dist (pressureArgs (Z y)) (MHD.rest,0) ≤ ε^5+M*ε :=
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


theorem Budget.columns (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ K H : ℝ, 0 < K ∧ 0 < H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
        {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
        (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
        (∀ j, P.period j = 2*Real.pi) → 0 < r → a 0 = -r → b 0 = r →
        Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
        (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
        ∀ z : Angles, let y := h.center z
        let β := deriv (deriv ((h.sheet z).G ∘ line y)) 0 / 6
        let τ := t₀ + T z
        let X := label (Y z)
        deriv ((h.sheet z).G ∘ line y) 0 = 0 ∧ k/6 ≤ β ∧ β ≤ (w.B₀+2)/6 ∧
        ∃ v : Q, let R := ε • (fixedEigen i).vector (pressureArgs v)
        (q₀.e.ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
        Tendsto (fun s => u.sol (physicalRay (h.sheet z).q (h.sheet z).F y s))
          (𝓝[<] (T z)) (𝓝 v.1) ∧
        ∀ x, |x-X| < columnWidth k w.Δ*ε^6 →
          (∀ t ∈ Ico 0 τ, event t x z ∈ u.dom) ∧
          Tendsto (fun t => u.sol (event t x z)) (𝓝[<] τ) (𝓝 (physicalTrace u τ z x)) ∧
          ‖physicalTrace u τ z x - v.1 -
            ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (x-X)) • R‖ ≤
            K*ε*|x-X|^(2/3:ℝ) := by
  obtain ⟨K,H,hK,hH,columns⟩ := w.columns_packed i hk M
  refine ⟨K,H,hK,hH,?_⟩
  filter_upwards [columns] with ε make
  intro P u q₀ a b t₀ κ r c A T Y h per hr left right src row init z
  obtain ⟨stationary,low,high,v,_,_,_,_,_,result⟩ := make h per hr left right src row init z
  exact ⟨stationary,low,high,v,result⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.columns_packed
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.columns

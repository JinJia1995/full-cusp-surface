import MHDFourCusp.TiltedMovingAbsolute
import MHDFourCusp.TiltedContactProfile

/-!
# Identification of the cubic constants on the left trace

The normal derivative commutes with the one-sided limit because
the stopping time does not vary along a fixed angle. Consequently
the curvature of the actual terminal spacing used in the signed
cube-root trace is the same as that of the incoming rescaling.
-/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8900
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X ea)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Roof (below slab terminal follow)
open Lifted (readSpacing)
open Collar (fixedEigen)
open scoped ContDiff

namespace Roof

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b τ B : ℝ} {T : Angles → ℝ} {f : X → E}

theorem vertical_deriv (hτ : 0 < τ) (lo : ∀ y, τ < T y) (g : ContDiff ℝ 1 T)
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (p : ∀ v ∈ below T a b, ‖fderiv ℝ f v‖ ≤ B)
    (q : ∀ v ∈ below T a b, ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ B)
    (z : Angles) {l r : ℝ} (mem : l+r ∈ Ioo a b) :
    HasDerivAt (fun t => terminal T f (z,l+t)) (terminal T (fderiv ℝ f) (z,l+r) ea) r := by
  have d := terminal_deriv hτ lo g sm p q (show (z,l+r) ∈ slab a b from mem)
  have step : HasDerivAt (fun t => (z,l+t)) ((0,1) : Base) r :=
    (hasDerivAt_const r z).prodMk ((hasDerivAt_id' r).const_add _)
  have pair := d.comp_hasDerivAt r step
  rw [ContinuousLinearMap.comp_apply,graph_apply (g.differentiable le_rfl)] at pair
  simp only [map_zero] at pair
  exact pair

end Roof

variable {ε t₀ κ k B : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

theorem CenteredPencil.beta_derivative
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (started : 0 < t₀) (g : ContDiff ℝ 1 T)
    (sm : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field x)
    (pay : ∀ x ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j h.field x‖ ≤ B)
    (z : Angles) :
    h.betaStar z = deriv (deriv ((h.sheet z).G ∘ line (h.center z))) 0 / 6 := by
  let y := h.center z
  let l := y.val 0
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have sm₁ (x) (hx : x ∈ below T (a 0) (b 0)) : ContDiffAt ℝ ∞ (fderiv ℝ h.field) x :=
    (sm x hx).fderiv_right (by simp)
  have first (x) (hx : x ∈ below T (a 0) (b 0)) := pay x hx (0+1) (by decide)
  have second (x) (hx : x ∈ below T (a 0) (b 0)) := pay x hx (0+1+1) (by decide)
  have third (x) (hx : x ∈ below T (a 0) (b 0)) := pay x hx (0+1+1+1) le_rfl
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at first second third
  have room : 0 ∈ span y := ⟨sub_neg.mpr (h.label_inside z).1,sub_pos.mpr (h.label_inside z).2⟩
  have mem (r) (hr : r ∈ span y) : l+r ∈ Ioo (a 0) (b 0) := by
    unfold l
    constructor <;> linarith only [hr.1,hr.2]
  obtain ⟨W,Z,R,D,tr⟩ := (h.sheet z).dynamics.cusp
  have match₀ := h.trial_trace z tr
  have same : (h.sheet z).G ∘ line y =ᶠ[𝓝 0]
      fun t => readSpacing (terminal T h.field (z,l+t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds room] with r hr
    have phase (j : Fin 2) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z (line y r) j := by
      obtain ⟨n,hn⟩ := h.phase z j
      refine ⟨n,hn.trans ?_⟩
      simp [offset,line_eq hr,Pi.single_apply,y]
    have read := (h.terminal_matches started z phase match₀).2.1
    have lab : (line y r).val 0 = l+r := by simp [line_eq hr,l]
    rw [lab] at read
    rw [read]
    exact (tr.spacing _).symm
  have slope : deriv ((h.sheet z).G ∘ line y) =ᶠ[𝓝 0]
      fun t => readSpacing (terminal T (fderiv ℝ h.field) (z,l+t) ea) := by
    filter_upwards [isOpen_Ioo.mem_nhds room,same.eventuallyEq_nhds] with r hr eq
    have d := Roof.vertical_deriv hτ h.floor g sm first second z (mem r hr)
    exact eq.deriv_eq.trans (readSpacing.hasFDerivAt.comp_hasDerivAt r d).deriv
  have d := Roof.vertical_deriv hτ h.floor g sm₁ second third z (mem 0 room)
  have dd := readSpacing.hasFDerivAt.comp_hasDerivAt 0
    ((ContinuousLinearMap.apply ℝ Q ea).hasFDerivAt.comp_hasDerivAt 0 d)
  have eq := slope.deriv_eq.trans dd.deriv
  rw [add_zero] at eq
  exact congrArg (fun x : ℝ => x/6) eq.symm

theorem Budget.identify (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      ∀ z, h.betaStar z = deriv (deriv ((h.sheet z).G ∘ line (h.center z))) 0 / 6 ∧
        h.FStar z = q₀.e.vector (pressureArgs (h.terminalState z)) := by
  obtain ⟨C,_,price⟩ := w.field_bounds i
  filter_upwards [price,w.time_c1 i,w.last_derivatives i hk] with ε cost clock words
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src z
  have pay := cost h started hr left right lo up
  have sm (x) (hx : x ∈ below T (a 0) (b 0)) := (pay x hx).1
  have bound (x) (hx : x ∈ below T (a 0) (b 0)) (j : ℕ) (hj : j ≤ 3) :=
    (pay x hx).2 j (hj.trans (by decide))
  have g := (clock h lo up).1
  refine ⟨h.beta_derivative started g sm bound z,?_⟩
  let y := h.center z
  obtain ⟨W,Z,R,D,tr⟩ := (h.sheet z).dynamics.cusp
  have trial := h.trial_trace z tr
  obtain ⟨Z₁,Z₂,Z₃,props,along⟩ := words (h.trial z) src (h.trial_last z) trial
  have room : 0 ∈ span y := ⟨sub_neg.mpr (h.label_inside z).1,sub_pos.mpr (h.label_inside z).2⟩
  have der : HasDerivAt (Z ∘ line y) (Z₁ y) 0 := by simpa only [line_zero] using (along y 0 room).2.1
  have normal := h.field_normal started g sm bound z trial der
  have read : h.terminalState z = Z y := (h.terminal_matches started z (h.phase z) trial).2.1
  rw [CenteredPencil.FStar,normal,read,(props y).2.2.2.2.2.2,h.zero,zero_smul,add_zero,(h.trial z).row]

#print axioms CenteredPencil.beta_derivative
#print axioms Budget.identify
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

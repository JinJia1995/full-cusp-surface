import MHDFourCusp.TiltedMovingCoherence
import MHDFourCusp.TiltedMovingProfile

/-!
# Terminal time and normal words of the original trial

The time word is evaluated on the unit-clock central ray. Only
an open interval in the pressure label is needed to recover the
normal word, even at a transverse period seam.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Roof (Base below slab terminal follow inset sectionAt angle_in)
open Lifted (readSpacing)
open scoped ContDiff

variable {ε t₀ κ B c k A : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

/-- The elapsed physical time derivative really is the trial's
time letter, not a partial derivative in the moving graph. -/
theorem field_time (started : 0 < t₀)
    (sm : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field x)
    (pay : ∀ x ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j h.field x‖ ≤ B)
    (z : Angles) {Z v : Icc a b → Q} {A : ℝ}
    (diff : Differential u (h.trial z).q (h.trial z).F (h.trial z).T
      (h.sheet z).G i ε A Z v) :
    follow T h.label (fderiv ℝ h.field) z et = v (h.center z) := by
  let d := h.trial z
  let y := h.center z
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have high := (Roof.follow_limits hτ h.floor h.label_inside sm pay z).1.eval_const et
  have step := h.approach z
  have timed := (diff.jetLimit.tendsto_at y).comp step
  refine tendsto_nhds_unique high (timed.congr' ?_)
  filter_upwards [step.eventually (Ioo_mem_nhdsLT d.pos)] with r hr
  let s := T z+r
  have hs : s ∈ Ico 0 d.T := ⟨hr.1.le,hr.2⟩
  have stop : d.T = T z := (h.time z).symm.trans (h.stop z)
  have inside : (s,z,y.val 0) ∈ below T (a 0) (b 0) :=
    ⟨hr.1,hr.2.trans_eq stop,h.label_inside z⟩
  have path : HasDerivAt (fun t : ℝ => ((t,z,y.val 0) : X)) et s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s (z,y.val 0))
  have left := ((sm _ inside).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t : ℝ => ((t,z,y.val 0) : X)) s path
  have ray : HasDerivAt (fun t => atLabel t y) (Cartesian.e none) s := by
    simpa only [one_smul] using
      ((hasDerivAt_id' s).smul_const (Cartesian.e none)).add_const (Cartesian.spatial 2 y)
  have dd := ((d.data s hs y).2.2.2.1.self_of_nhds).differentiableAt (by simp)
  have right := dd.hasFDerivAt.comp_hasDerivAt (f := fun t => atLabel t y) s ray
  have same : (fun t => h.field (t,z,y.val 0)) =ᶠ[𝓝 s]
      fun t => state d.q (d.F (atLabel t y)) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact congrArg Prod.snd (h.joint_read started z (h.phase z) ⟨ht.1.le,ht.2⟩)
  change jet [none] (state d.q ∘ d.F) (atLabel s y) =
    fderiv ℝ h.field (inset T r (z,y.val 0)) et
  rw [Roof.inset_eq]
  exact (right.congr_of_eventuallyEq same).unique left

theorem field_normal (started : 0 < t₀) (g : ContDiff ℝ 1 T)
    (sm : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field x)
    (pay : ∀ x ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j h.field x‖ ≤ B)
    (z : Angles) {W A : Icc a b → ℝ} {Z : Icc a b → Q} {R : Icc a b → State}
    (tr : DomainTrace u (h.trial z).q (h.trial z).F (h.trial z).T (h.sheet z).G W Z R A)
    {v : Q} (step : HasDerivAt (Z ∘ line (h.center z)) v 0) :
    follow T h.label (fderiv ℝ h.field) z ea = v := by
  let y := h.center z
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have first (x) (hx : x ∈ below T (a 0) (b 0)) := pay x hx (0+1) (by decide)
  have second (x) (hx : x ∈ below T (a 0) (b 0)) := pay x hx (0+1+1) (by decide)
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at first second
  have mem : (z,y.val 0) ∈ slab (a 0) (b 0) := h.label_inside z
  have deriv := Roof.terminal_deriv hτ h.floor g sm first second mem
  have room : 0 ∈ span y := ⟨sub_neg.mpr (h.label_inside z).1,sub_pos.mpr (h.label_inside z).2⟩
  let p := fun r : ℝ => (z,y.val 0+r)
  have at_zero : p 0 = (z,y.val 0) := by simp [p]
  have ray : HasDerivAt p ((0,1) : Base) 0 :=
    (hasDerivAt_const 0 z).prodMk ((hasDerivAt_id' (0:ℝ)).const_add _)
  have point : HasFDerivAt (terminal T h.field)
      ((terminal T (fderiv ℝ h.field) (z,y.val 0)).comp
        (fderiv ℝ (Roof.graph T) (z,y.val 0))) (p 0) := by
    rw [at_zero]
    exact deriv
  have direct := point.comp_hasDerivAt 0 ray
  have same : terminal T h.field ∘ p =ᶠ[𝓝 0] Z ∘ line y := by
    filter_upwards [isOpen_Ioo.mem_nhds room] with r hr
    have phase (j : Fin 2) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z (line y r) j := by
      obtain ⟨n,hn⟩ := h.phase z j
      refine ⟨n,hn.trans ?_⟩
      simp [offset,line_eq hr,Pi.single_apply,y]
    have read := (h.terminal_matches started z phase tr).2.1
    have eq : (line y r).val 0 = y.val 0 + r := by simp [line_eq hr]
    rw [eq] at read
    exact read
  have eq := direct.unique (step.congr_of_eventuallyEq same)
  rw [ContinuousLinearMap.comp_apply,Roof.graph_apply (g.differentiable le_rfl)] at eq
  simp only [map_zero] at eq
  exact eq

theorem field_positive (started : 0 < t₀) (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (x : Base) (hx : x ∈ slab (a 0) (b 0)) :
    0 ≤ readSpacing (terminal T h.field x) := by
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up
    (show x.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hx) x.1
  obtain ⟨W,Z,R,A,tr⟩ := (h.sheet x.1).dynamics.cusp
  rw [h.chart,h.map,h.time] at tr
  have eq := (h.terminal_matches started x.1 phase tr).2.1
  rw [lab] at eq
  rw [show terminal T h.field x = Z y from eq]
  change 0 ≤ (Z y).2.1.1
  rw [tr.spacing]
  exact (h.sheet x.1).last.nonneg y

end CenteredPencil

#print axioms CenteredPencil.field_time
#print axioms CenteredPencil.field_normal
#print axioms CenteredPencil.field_positive
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

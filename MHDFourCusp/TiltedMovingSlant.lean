import MHDFourCusp.TiltedMovingTilt

/-!
# Uniform angular derivative prices throughout the open physical graph

No spatial or temporal derivative of a selected clock slope enters
these estimates. They are bounds in unscaled pressure coordinates.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7300
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart Axis dy)
open CartesianEnergy (perturbedProblem)
open Roof (Base below slab)
open Lifted (tilt readTilt)
open scoped ContDiff

variable {ε t₀ κ c k A : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

theorem Roof.intermediate {v : X} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {a b C : ℝ} (j : ℕ) (hC : 0 ≤ C) (hv : v ∈ below T a b)
    (sm : ∀ x ∈ below T a b, ContDiffAt ℝ ∞ f x)
    (pay : ∀ x ∈ below T a b, ‖iteratedFDeriv ℝ (j+1) f x‖ ≤ C)
    {e : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) E}
    (entry : Tendsto (fun r => iteratedFDeriv ℝ j f (r,v.2)) (𝓝[>] 0) (𝓝 e)) :
    ‖iteratedFDeriv ℝ j f v - e‖ ≤ C*v.1 := by
  have path : Tendsto (fun s : ℝ => (s,v.2)) (𝓝[<] v.1) (𝓝 v) :=
    (show Tendsto (fun s : ℝ => s) (𝓝[<] v.1) (𝓝 v.1) from tendsto_id.mono_left
      nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have last := (Roof.jet_smooth (sm _ hv) j).continuousAt.tendsto.comp path
  refine Roof.vertical_price (f := iteratedFDeriv ℝ j f) hv.1 C hC ?_ entry last
  intro r hr
  have mem : (r,v.2) ∈ below T a b := ⟨hr.1,hr.2.trans hv.2.1,hv.2.2⟩
  refine ⟨(Roof.jet_smooth (sm _ mem) j).differentiableAt (by simp),?_⟩
  rw [norm_fderiv_iteratedFDeriv]
  exact pay _ mem

theorem Roof.linear_price {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {x : E} (g : F →L[ℝ] G) (n : ℕ) (sm : ContDiffAt ℝ n f x) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ ‖g‖*‖iteratedFDeriv ℝ n f x‖ := by
  rw [g.iteratedFDeriv_comp_left sm le_rfl]
  exact g.norm_compContinuousMultilinearMap_le _

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

def slant : X → Angles := readTilt ∘ h.field

theorem slant_entry
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (g : Continuous T) (src : Source u q₀ t₀ ε c k A a b) (j : ℕ)
    {x : Base} (hx : x ∈ slab (a 0) (b 0)) {y : Icc a b}
    (lab : y.val 0 = x.2) (phase : ∀ v, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset x.1 y v) :
    Tendsto (fun s => iteratedFDeriv ℝ j h.slant (s,x)) (𝓝[>] 0)
      (𝓝 (iteratedFDeriv ℝ j (Lifted.lift t₀ (tilt q₀)) (0,Lifted.side y.val,y.val 0))) := by
  let d := h.trial x.1
  refine Lifted.entry_jet (f := tilt d.q) (h.duration x.1).1 lab phase
    (fun v => Lifted.tilt_period (h.periodic x.1 v))
    (Lifted.tilt_smooth (src.smooth y).graph) (Lifted.tilt_germ d y src) ?_ j
  intro s hs
  have mem : (s,x) ∈ below T (a 0) (b 0) := ⟨hs.1,hs.2,hx⟩
  exact (h.field_germ lo up g mem).mono fun _ eq => congrArg readTilt eq

end CenteredPencil

theorem Budget.slant_bound (w : Budget) (i : Family) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (π : Point →L[ℝ] F),
      (∀ j : Axis, π (dy j) = 0) → ∀ (f : F → ℝ),
      (∀ y : Icc a b, ∃ p, ∀ α : Word, α.length ≤ 12 →
         ‖jet α q₀.Φ (atLabel t₀ y) - jet α (f ∘ π) p‖ ≤ ε^110) →
      ∀ v ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 11 →
        ‖iteratedFDeriv ℝ j h.slant v‖ ≤ C*ε^50 := by
  obtain ⟨B,hB,price⟩ := w.field_bounds i
  have hP := Lifted.tiltPrice_nonneg
  have hD : 0 ≤ ‖readTilt‖*B := by positivity
  refine ⟨‖readTilt‖*B*2+Lifted.tiltPrice,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,price,w.time_c1 i] with ε he cost reg
  intro ξ u q₀ a b t₀ κ r c k A T Y h started hr left right lo up src F _ _ π hπ f compare v hv j hj
  have full := cost h started hr left right lo up
  have sm (x) (hx : x ∈ below T (a 0) (b 0)) : ContDiffAt ℝ ∞ h.slant x :=
    readTilt.contDiff.contDiffAt.comp (f := h.field) _ (full _ hx).1
  have bound (x) (hx : x ∈ below T (a 0) (b 0)) :
      ‖iteratedFDeriv ℝ (j+1) h.slant x‖ ≤ ‖readTilt‖*B :=
    (Roof.linear_price readTilt (j+1)
      ((full x hx).1.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((j+1 : ℕ) : ℕ∞)))))).trans
      (mul_le_mul_of_nonneg_left ((full _ hx).2 _ (Nat.succ_le_succ hj)) (norm_nonneg _))
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up
    (show v.2.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hv.2.2) v.2.1
  have entry := h.slant_entry lo up (reg h lo up).1.continuous src j hv.2.2 lab phase
  have change := Roof.intermediate j hD hv sm bound entry
  let z : X := (0,Lifted.side y.val,y.val 0)
  have atZ : Lifted.point t₀ z = atLabel t₀ y := by unfold z; rw [Lifted.direct,add_zero]
  have base : ContDiffAt ℝ ∞ q₀.Φ (Lifted.point t₀ z) := by rw [atZ]; exact (src.smooth y).graph
  obtain ⟨p,hp⟩ := compare y
  have small := Lifted.tilt_entry_bound t₀ z base π hπ f (p := p)
    (fun α hα => by rw [atZ]; exact hp α hα) j hj
  have time : v.1 ≤ 2*ε^50 := hv.2.1.le.trans (h.duration _).2
  have sh : ε^110 ≤ ε^50 := pow_le_pow_of_le_one he.1.le he.2.le (by decide)
  rw [add_mul,mul_assoc (‖readTilt‖*B)]
  apply sub_le_iff_le_add.mp
  exact ((sub_le_sub_left (small.trans (mul_le_mul_of_nonneg_left sh hP)) _).trans
    (norm_sub_norm_le _ _)).trans (change.trans (mul_le_mul_of_nonneg_left time hD))

#print axioms CenteredPencil.slant_entry
#print axioms Budget.slant_bound
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

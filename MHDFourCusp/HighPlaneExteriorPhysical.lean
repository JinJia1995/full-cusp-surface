import MHDFourCusp.HighPlaneExterior

/-! Exact identification of the exterior iterates in the plane
physical coordinates. No estimates are used in the chain rule. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Chain Filter Set Topology
open MHD MHD.PlaneEquations MHD.Pressure Regional
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
local notation "Σ₀" => Sample i ρ L B

def oldGraph (c : Σ₀) := Interaction.graph (c.w.ch.position 0 0)

theorem oldGraph_smooth (c : Σ₀) :
    ContDiffAt ℝ ∞ (oldGraph c) (original c) :=
  contDiffAt_fst.prodMk ((c.w.ch.trajectory.smooth 0 0).contDiffAt (inside_closed (original_box c)))

theorem graph_spacing (c : Σ₀) {z : Point} (hz : z ∈ past c.start (c.τ i) (c.a i)) :
    Interaction.spacing (c.w.ch.position 0 0) z = c.w.ch.position 1 0 z := by
  have hd := ((c.w.ch.trajectory.gradient 0 0 z
    ⟨Ioo_subset_Ioc_self hz.1,hz.2⟩).hasFDerivAt (inside_closed hz)).fderiv
  simp [Interaction.spacing,hd,Mixed.differential_apply]

theorem graph_nonzero (c : Σ₀) {z : Point} (hz : z ∈ past c.start (c.τ i) (c.a i)) :
    c.w.ch.position 1 0 z ≠ 0 := by
  rw [c.w.ch.trajectory.eq 1 0 hz]
  exact (c.w.ch.pos _ hz).ne'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def physDx (f : Point → E) := Chain.directional axis true f

def physIter (f : Point → E) : ℕ → Point → E
  | 0 => f
  | n+1 => physDx (physIter f n)

theorem cartDx_pull (c : Σ₀) {g : Point → E}
    (hg : ContDiffAt ℝ ∞ g (oldGraph c (original c))) :
    cartDx c (g ∘ oldGraph c) =ᶠ[𝓝 (original c)] physDx g ∘ oldGraph c := by
  have ht := (oldGraph_smooth c).continuousAt.tendsto
  filter_upwards [original_open c,ht.eventually (Cusp.Entry.diff_near hg)] with z hz hg'
  have hx := ((c.w.ch.trajectory.smooth 0 0).contDiffAt (inside_closed hz)).differentiableAt (by simp)
  have he := (Interaction.graph_derivatives hx hg').2
  unfold cartDx oldInv physDx Chain.directional
  change (c.w.ch.position 1 0 z)⁻¹ • fderiv ℝ (g ∘ oldGraph c) z (0,1) =
    fderiv ℝ g (oldGraph c z) (0,1)
  rw [show oldGraph c = Interaction.graph (c.w.ch.position 0 0) from rfl,he,
    graph_spacing c hz,inv_smul_smul₀ (graph_nonzero c hz)]

theorem cartIter_pull (c : Σ₀) {f g : Point → E}
    (hg : ContDiffAt ℝ ∞ g (oldGraph c (original c)))
    (h : f =ᶠ[𝓝 (original c)] g ∘ oldGraph c) (n : ℕ) :
    cartIter c f n =ᶠ[𝓝 (original c)] physIter g n ∘ oldGraph c := by
  have hr : ∀ m, ContDiffAt ℝ ∞ (physIter g m) (oldGraph c (original c)) := by
    intro m
    induction m with
    | zero => exact hg
    | succ m ih => exact Cusp.Entry.dir_smooth axis true ih
  induction n with
  | zero => exact h
  | succ n ih =>
    change cartDx c (cartIter c f n) =ᶠ[𝓝 (original c)] physDx (physIter g n) ∘ oldGraph c
    have he := (Germ.mixed_eventuallyEq axis [true] ih).mono (fun z hz => by
      change cartDx c (cartIter c f n) z = cartDx c (physIter g n ∘ oldGraph c) z
      exact congrArg (fun v => oldInv c z • v) hz)
    exact Filter.EventuallyEq.trans he (cartDx_pull c (hr n))

def scaledPhys (c : Σ₀) (z : Point) := c.ε⁻¹ • (c.U z - MHD.rest)

theorem scaled_phys_pull (c : Σ₀) :
    scaledOldState c =ᶠ[𝓝 (original c)] scaledPhys c ∘ oldGraph c := by
  filter_upwards [original_open c] with z hz
  simp only [scaledOldState,scaledPhys,Function.comp_apply,oldGraph,Interaction.graph,
    c.w.ch.trajectory.eq 0 0 hz]
  rw [c.w.ch.value.eq hz]
  rfl

theorem oldGraph_point (c : Σ₀) : oldGraph c (original c) = (c.v.1,c.w.Φ c.v) := rfl

theorem scaled_phys_smooth (c : Σ₀) :
    ContDiffAt ℝ ∞ (scaledPhys c) (oldGraph c (original c)) := by
  have hp : PlaneFlow.Below c.T (oldGraph c (original c)) := by
    rw [oldGraph_point,(c.w.physical c.box c.interior_time.2).1]
    exact (c.h.ready.attained_in (half_sub (original_box c))).below
  exact contDiffAt_const.smul (((c.h.ready.formation.regular.smooth _ hp).self_of_nhds).sub contDiffAt_const)

variable {j : ℝ}
local notation "Σₑ" => Exterior (i := i) (ρ := ρ) (L := L) (B := B) j
local notation "fₑ" => comap (Subtype.val : Σₑ → Σ₀) (Sample.incoming i ρ L B)

theorem exterior_physical_plane (hj : 0 < j) (n : ℕ) :
    Uniform fₑ (fun e : Σₑ => physIter (scaledPhys e.val) n (oldGraph e.val (original e.val))) := by
  apply (exterior_scaled_state hj n).congr
  exact Eventually.of_forall fun e =>
    (cartIter_pull e.val (scaled_phys_smooth e.val) (scaled_phys_pull e.val) n).self_of_nhds

end MHDFourCusp.Terminal.EntranceCell.Dilation
end

#print axioms MHDFourCusp.Terminal.EntranceCell.Dilation.exterior_physical_plane

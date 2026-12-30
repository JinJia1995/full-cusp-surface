import MHDFourCusp.MaterialPath
import MHDFourCusp.PlaneDevelopment

/-!
# The magnetic constraint for plane data at first order

With vanishing transverse derivatives, the two non-material terms
in the longitudinal induction equation cancel. Thus the longitudinal
magnetic induction is transported without a source. Each event of the
development has a material path back to the original Cauchy surface.
Only after recovering the constant value throughout the domain do we
differentiate this identity to obtain the divergence constraint.

No second derivatives, uniform time slab or obliqueness of the state
are used here.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional.PlaneConstraint

open Cusp Cusp.FullBoundary Cusp.Cartesian Set Filter Topology MHD MHD.Divergence
variable {ε : ℝ} (d : Development (planeProblem ε)) {x : Space 2}

/-- The symmetry input is needed only at positive times. -/
abbrev Transverse : Prop :=
  ∀ x ∈ d.dom, 0 < time 2 x → ∀ j : Fin 2, fderiv ℝ d.sol x (e (some j.succ)) = 0

theorem interior_diff (hx : x ∈ d.dom) (ht : 0 < time 2 x) :
    DifferentiableAt ℝ d.sol x :=
  ((d.smooth _ hx).contDiffAt (world_nhds ht)).differentiableAt le_rfl

theorem interior_solves (hx : x ∈ d.dom) (ht : 0 < time 2 x) :
    SolvesAt d.sol x :=
  (MaterialPath.solves_near d (Subset.refl Ω) hx ht).self_of_nhds

/-- The derivative of a transported component vanishes along the
interior of a material path. The endpoints need only continuity. -/
theorem constant_of_transport (k : Slot) (c : ℝ)
    (h₀ : ∀ y, data ε y k = c)
    (hmat : ∀ y ∈ d.dom, 0 < time 2 y →
      material (d.sol y) (fderiv ℝ d.sol y dt) (Divergence.spatial d.sol y) k = 0)
    (hx : x ∈ d.dom) : d.sol x k = c := by
  obtain ⟨γ,hγ⟩ := MaterialPath.exists_path d hx
  have hT : 0 ≤ time 2 x := d.nonneg hx
  have hbase := hγ.clock 0 (left_mem_Icc.mpr hT)
  have hi : d.sol (γ 0) k = c := by
    rw [d.trace _ hbase]
    exact h₀ (Cartesian.longitudinal 2 (γ 0))
  rcases hT.eq_or_lt with he | ht
  · rw [he,hγ.stop] at hi
    exact hi
  have hc : ContinuousOn (field d.sol k ∘ γ) (Icc 0 (time 2 x)) :=
    ((coord k).continuous.comp_continuousOn d.cont).comp hγ.cont hγ.live
  have hd (s) (hs : s ∈ Ioo 0 (time 2 x)) :
      HasDerivAt (field d.sol k ∘ γ) 0 s := by
    have mem := hγ.live (Ioo_subset_Icc_self hs)
    have tm : 0 < time 2 (γ s) := by
      rw [hγ.clock _ (Ioo_subset_Icc_self hs)]
      exact hs.1
    have h := interior_diff d mem tm
    have eq : D (flow (d.sol (γ s))) (field d.sol k) (γ s) = 0 := by
      rw [D_flow]
      simp only [D_field h]
      exact hmat _ mem tm
    rw [← eq]
    exact (field_diff h k).hasFDerivAt.comp_hasDerivAt _ (hγ.ode _ hs)
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) ht hc hd
  have he := sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_ne_zero.mpr ht.ne'))
  simpa only [Function.comp_apply,field,hγ.stop,hi] using he

/-- The entropy is also transported and does not require symmetry. -/
theorem entropy (hx : x ∈ d.dom) : d.sol x S = Real.log (3/5) :=
  constant_of_transport d S _ (fun y => (data_components ε y).2.2.2)
    (fun _ hy ht => physical_at (interior_solves d hy ht) S) hx

/-- The longitudinal derivative of the longitudinal velocity occurs
with equal coefficients and opposite signs, without using div B = 0. -/
theorem induction_transport (h : Transverse d) (hx : x ∈ d.dom) (ht : 0 < time 2 x) :
    material (d.sol x) (fderiv ℝ d.sol x dt) (Divergence.spatial d.sol x) (mag 0) = 0 := by
  have he := physical_at (interior_solves d hx ht) (mag 0)
  change material (d.sol x) (fderiv ℝ d.sol x dt) (Divergence.spatial d.sol x) (mag 0) +
    d.sol x (mag 0) * divV (Divergence.spatial d.sol x) -
    magneticDerivative (d.sol x) (Divergence.spatial d.sol x) (v 0) = 0 at he
  have hz (j : Fin 2) : Divergence.spatial d.sol x j.succ = 0 := h x hx ht j
  rw [divV,Fin.sum_univ_succ] at he
  simp only [hz,PiLp.zero_apply,Finset.sum_const_zero,add_zero] at he
  rw [magneticDerivative,Fin.sum_univ_succ] at he
  simpa only [hz,PiLp.zero_apply,Finset.sum_const_zero,mul_zero,add_zero,
    add_sub_cancel_right] using he

theorem normal_induction (h : Transverse d) (hx : x ∈ d.dom) : d.sol x (mag 0) = 1 :=
  constant_of_transport d (mag 0) _ (fun y => (data_components ε y).2.2.1 0)
    (fun _ hy ht => induction_transport d h hy ht) hx

/-- At a positive-time point the domain contains a whole neighborhood,
so the identity just proved can be differentiated in every direction. -/
theorem normal_derivative (h : Transverse d) (hx : x ∈ d.dom) (ht : 0 < time 2 x)
    (u : Space 2) : fderiv ℝ d.sol x u (mag 0) = 0 := by
  have he : field d.sol (mag 0) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    eventually_of_mem (d.nhds_of_pos hx ht) fun _ hy => normal_induction d h hy
  rw [← D_field (interior_diff d hx ht),D,he.fderiv_eq,fderiv_const_apply]
  rfl

theorem divB_zero (h : Transverse d) (hx : x ∈ d.dom) (ht : 0 < time 2 x) :
    divB d.sol x = 0 := by
  have hz (j : Fin 2) : Divergence.spatial d.sol x j.succ = 0 := h x hx ht j
  have h₀ : Divergence.spatial d.sol x 0 (mag 0) = 0 := normal_derivative d h hx ht _
  rw [divB_eq (interior_diff d hx ht),Fin.sum_univ_succ,h₀]
  simp only [hz,PiLp.zero_apply,Finset.sum_const_zero,add_zero]

/-- On the initial slice the one-sided jet has the prescribed spatial
derivatives. All three magnetic components of the datum are constant. -/
theorem initial_div (ht : time 2 x = 0) : MaterialPath.physicalDiv d x = 0 := by
  rw [MaterialPath.initial_at d ht,datumDiv]
  apply Finset.sum_eq_zero
  intro i _
  let f := MaterialPath.datum (Cauchy.Native.unperturbed ε)
  have hf : DifferentiableAt ℝ f (position x) :=
    (MaterialPath.datum_derivative d _).differentiableAt
  have he : coord (mag i) ∘ f = fun _ => rest (mag i) := by
    funext y
    exact (data_components ε (y 0)).2.2.1 i
  have hh := ((coord (mag i)).hasFDerivAt.comp (position x) hf.hasFDerivAt).fderiv
  rw [he,fderiv_const_apply] at hh
  exact (DFunLike.congr_fun hh (Pi.single i (1:ℝ))).symm

/-- The physical divergence, defined using the future-side derivative
on the initial surface, vanishes on the entire development. -/
theorem constraint (h : Transverse d) (hx : x ∈ d.dom) :
    MaterialPath.physicalDiv d x = 0 := by
  rcases (show 0 ≤ time 2 x from d.nonneg hx).eq_or_lt with he | ht
  · exact initial_div d he.symm
  exact (MaterialPath.physicalDiv_eq d hx ht).trans (divB_zero d h hx ht)

/-- In particular the induction equation is in conservation form, with
no term proportional to the divergence of the magnetic field. -/
theorem conservative (h : Transverse d) (hx : x ∈ d.dom) (ht : 0 < time 2 x)
    (i : Fin 3) : D dt (field d.sol (mag i)) x + fluxDiv d.sol i x = 0 := by
  have he := induction_conservative (interior_diff d hx ht) (interior_solves d hx ht) i
  rwa [divB_zero d h hx ht,mul_zero,add_zero] at he

theorem physical_system (h : Transverse d) (hx : x ∈ d.dom) (ht : 0 < time 2 x) :
    (∀ k, physical (d.sol x) (fderiv ℝ d.sol x dt) (Divergence.spatial d.sol x) k = 0) ∧
    (∀ i, D dt (field d.sol (mag i)) x + fluxDiv d.sol i x = 0) ∧
    divB d.sol x = 0 :=
  ⟨physical_at (interior_solves d hx ht),conservative d h hx ht,divB_zero d h hx ht⟩

end MHDFourCusp.Regional.PlaneConstraint
end

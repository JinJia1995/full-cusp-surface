import MHDFourCusp.TiltedJointMixedUnits
import MHDFourCusp.TiltedMaterialColumns
import MHDFourCusp.TiltedPrimalPaidClock
import MHDFourCusp.TiltedRowClock

/-!
# Uniform inputs for the mixed image

The residual derivative in the state direction is evaluated on the
unscaled value symbol. Its compact derivative bound and the two slope
bounds are independent of the pressure amplitude.
-/
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 4200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology Set
open PressureRows (Axis Eigen Data HasD D dy)
open Recovery.Product
open scoped ContDiff

private theorem mixed_state_direction (e : Eigen) (z : Q) (u : State)
    (hr : (symbols e).RegularAt z) (hu : z.1 ∈ Ω)
    (he : e.Regular (Normal.Symbols.uk z)) :
    let f := e.frame (unpackValue z)
    projectedLowerState f u =
      fixedVMap f.V (fderiv ℝ (ValueRate.rhs (symbols e)) z (u,0,0)) := by
  intro f
  let h : Data := ⟨u,0,0,0,0⟩
  let R := ValueRate.rhs (symbols e)
  have hp := value_rhs_arbitrary_fixed_projection e (unpackValue z) h he hu
  rw [pack_unpackValue] at hp
  have hR := (HasD.eval ((ValueRate.rhs_smooth hr).differentiableAt (by simp))
    (pack h)).linear (fixedVMap f.V)
  have ht : f.polarizedValueDerivative h = fixedVMap f.V (fderiv ℝ R z (u,0,0)) :=
    hp.unique hR
  rw [← ht, PressureRows.Frame.polarized_derivative]
  simp only [projectedLowerState,PressureRows.Frame.G'_eq,PressureRows.Frame.R',
    PressureRows.Frame.Λ',PressureRows.Frame.turn,PressureRows.Frame.dot,
    PressureRows.Frame.skew,PressureRows.Frame.div,h,Pi.zero_apply,zero_smul,
    smul_zero,mul_zero,map_zero,Finset.sum_const_zero,add_zero,zero_add,sub_zero]

def ProjectedBounds (e : Eigen) (z : Q) (C : ℝ) : Prop :=
  let f := e.frame (unpackValue z)
  (∀ u, ‖projectedLowerState f u‖ ≤ C*‖u‖) ∧
    (∀ k, ‖f.σ • f.turn k‖ ≤ C*‖k‖) ∧ |f.σ| ≤ C

theorem projected_bounds_uniform (e : Eigen) {K : Set Q} (hK : IsCompact K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, z.1 ∈ Ω → e.Regular (Normal.Symbols.uk z) →
      ProjectedBounds e z C := by
  obtain ⟨V,hV,hv⟩ := compact_value (f := fun z => ((symbols e).coeff z).V) hK
    (fun z hz => (hr z hz).smooth.V)
  obtain ⟨D,hD,hd⟩ := compact_value (f := fderiv ℝ (ValueRate.rhs (symbols e))) hK
    (fun z hz => (ValueRate.rhs_smooth (hr z hz)).fderiv_right (m := ∞) (by simp))
  obtain ⟨S,hS,hs⟩ := compact_value (f := fun z => ((symbols e).coeff z).σ) hK
    (fun z hz => (hr z hz).smooth.σ)
  obtain ⟨R,hR,hrk⟩ := compact_value (f := fun z => ((symbols e).coeff z).Ri) hK
    (fun z hz => contDiffAt_pi.mpr (hr z hz).smooth.Ri)
  let C := (1+V)*D + S*(2*R) + S
  have h₁ : (1+V)*D ≤ C := by unfold C; exact (le_add_of_nonneg_right
    (by positivity : 0 ≤ S*(2*R))).trans (le_add_of_nonneg_right hS)
  have h₂ : S*(2*R) ≤ C := by unfold C; exact (le_add_of_nonneg_left
    (by positivity : 0 ≤ (1+V)*D)).trans (le_add_of_nonneg_right hS)
  have h₃ : S ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,hS.trans h₃,?_⟩
  intro z hz hu he
  let f := e.frame (unpackValue z)
  have hσ : |f.σ| ≤ S := by rw [← Real.norm_eq_abs]; exact hs z hz
  refine ⟨?_,?_,hσ.trans h₃⟩
  · intro u
    rw [mixed_state_direction e z u (hr z hz) hu he]
    have hu₀ : ‖((u,0,0) : Q)‖ ≤ ‖u‖ := by simp [Prod.norm_def]
    have hF : ‖fixedVMap f.V‖ ≤ 1+V := fixedVMap_bound (hv z hz)
    refine (apply_le hF (apply_le (hd z hz) hu₀)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  · intro k
    have ht : ‖f.turn k‖ ≤ 2 * (‖k‖*R) := by
      refine (norm_sum_le _ _).trans (axis_two fun i => ?_)
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm k i)
        ((norm_le_pi_norm f.RK i).trans (hrk z hz)) (norm_nonneg _) (norm_nonneg _)
    refine (scalar_le hσ ht).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg k)))
    ring

theorem NativeData.normalized_eigen (d : NativeData) (r : d.Regular) :
    d.e.Regular (Normal.Symbols.uk (d.zN d.x)) := by
  have h := r.smooth.valid.eigen
  rw [r.units] at h
  have hr := r.normalized.self_of_nhds
  refine ⟨hr.Λ.differentiableAt (by simp),hr.R.differentiableAt (by simp),?_,?_⟩
  · filter_upwards [h.eigen] with w hw
    change d.e.M w (d.ε • d.e.vector w) = 0 at hw
    rw [map_smul] at hw
    exact (smul_eq_zero.mp hw).resolve_left r.amp.ne'
  · filter_upwards [h.unit] with w hw
    change d.ε⁻¹ * d.e.ℓ (d.ε • d.e.vector w) = 1 at hw
    rwa [map_smul,smul_eq_mul,inv_mul_cancel_left₀ r.amp.ne'] at hw

/-- A derivative of the undivided tilt has a factor ε, including
for the empty word. All positive lapse jets have the same factor. -/
theorem mixed_clock_family (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (N : ℕ)
    {X : Set Point} (hX : IsCompact X) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ ψ, Ξ.Mem ψ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ X,
      let g := lowerLapse ψ ε
      (∀ β : Word, 0 < β.length → β.length ≤ N →
        ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ ε * Γ) ∧
      (∀ i : Axis, ∀ β : Word, β.length ≤ N →
        ‖jet β (clockScalar (F := State × ℝ) (fun z => -lowerClockSlope t g z i)) x‖ ≤ ε * Γ) := by
  obtain ⟨G,hG,hg⟩ := primal_profile_family Ξ N hX
  choose A hA h₀ using fun i : Axis => (Ξ.slope (-t) i).jet_bound N hX
  let Γ := G + ∑ i, A i
  have hG' : G ≤ Γ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA i)
  refine ⟨Γ,hG.trans hG',?_⟩
  intro ψ hmem ε he he₁ x hx g
  constructor
  · intro β hb hn
    exact ((hg ψ hmem ε he.le he₁ x hx).2 β hb hn).trans
      (mul_le_mul_of_nonneg_left hG' he.le)
  · intro i β hn
    let a := fun z => (-t) z * D (dy i) ψ z
    have ha : (Ξ.slope (-t) i).Mem a := hmem.slope (-t) i
    have h₁ : ContDiffAt ℝ ∞ a x := ha.smooth.contDiffAt
    have heq : (fun y => -lowerClockSlope t g y i) = fun y => ε • a y := by
      funext y
      change -(t y * D (dy i) (lowerLapse ψ ε) y) = ε * ((-t) y * D (dy i) ψ y)
      rw [lowerLapse_derivative ψ ε y _ (hmem.smooth.differentiable (by simp) y),
        ContinuousLinearMap.neg_apply]
      ring
    have hj : jet β (fun y => ε • a y) x = ε • jet β a x :=
      jet_linear h₁ (ε • ContinuousLinearMap.id ℝ ℝ) β
    have hs : ContDiffAt ℝ ∞ (fun y => ε • a y) x := contDiffAt_const.smul h₁
    rw [heq]
    refine (lower_clock_scalar_bound (State × ℝ) hs β).trans ?_
    rw [hj,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left ((h₀ i _ ha x hx β hn).trans
      ((Finset.single_le_sum (f := A) (fun j _ => hA j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left hG))) he.le

theorem mixed_clock_uniform (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (N : ℕ)
    {X : Set Point} (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ X,
      let g := lowerLapse ψ ε
      (∀ β : Word, 0 < β.length → β.length ≤ N →
        ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ Γ) ∧
      (∀ i : Axis, ∀ β : Word, 0 < β.length → β.length ≤ N →
        ‖jet β (clockScalar (F := State × ℝ) (fun z => -lowerClockSlope t g z i)) x‖ ≤ Γ) := by
  obtain ⟨Γ,hΓ,h⟩ := mixed_clock_family t (.fixed ψ hψ) N hX
  refine ⟨Γ,hΓ,?_⟩
  intro ε he he₁ x hx g
  have hb := h ψ (ClockProfiles.fixed_mem ψ hψ) ε he he₁ x hx
  have hΓ' := mul_le_of_le_one_left hΓ he₁
  exact ⟨fun β hp hn => (hb.1 β hp hn).trans hΓ',
    fun i β _ hn => (hb.2 i β hn).trans hΓ'⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.projected_bounds_uniform
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.mixed_clock_uniform

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.mixed_clock_family

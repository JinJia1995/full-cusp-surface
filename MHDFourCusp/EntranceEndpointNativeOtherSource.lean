import MHDFourCusp.EntranceEndpointAllForcingUnits
import MHDFourCusp.EntranceEndpointNative
import MHDFourCusp.EntranceEndpointClockBound

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open scoped ContDiff

/-- For the rough and geometric tests one can estimate the entire
native endpoint without separating the linear state direction.
The normalized physical gradient is estimated only after the
actual clock pulls it back to the fixed first array. -/
theorem entrance_endpoint_native_other_source
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε G B : ℝ) (out un : Rows →L[ℝ] TestBlock),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun i : Axis => t x * D (dy i) g x
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    zN x ∈ K → 0 < α.length → α.length ≤ N →
    t dt = 1 → t db = 0 → (∀ i : Axis, t (dy i) = 0) →
    DifferentiableAt ℝ g x → D dt g x = 0 → D db g x = 0 → g x ≠ 0 →
    q.Valid p → ContDiffAt ℝ ∞ z x →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    |g x| ≤ G → ‖physicalTiltedArrayCLM (g x) a‖ ≤ B →
    (∀ v, out (scaleRows ε 1 v) = ε • un v) →
    (∀ v, out (scaleRows 1 ε⁻¹ v) = un v) →
    (∀ v, out (scaleRows (ε*ε) ε v) = (ε*ε) • un v) →
    let ξ := gradient (state q) p
    let D := fun y => forcing q.e y - operator q.e y ξ
    let E := g x • out (jet α (D ∘ z) x)
    let S := pulledScaledSize q F ε N m x
    m ^ power α * (Real.sqrt (q.J p) * ‖E‖) ≤ G*‖un‖*(C₀+B*C₁)*S := by
  have hU₀ := zero_le_one.trans hU
  obtain ⟨CF,hCF,hCompF⟩ := composition N N hKC hU₀ (fun y hy => forcing_smooth (hrK y hy))
  obtain ⟨CO,hCO,hCompO⟩ := composition N N hKC hU₀ (fun y hy => op_smooth (hrK y hy))
  refine ⟨CF,CO*U,hCF,mul_nonneg hCO hU₀,?_⟩
  intro q t d₀ g x α m ε G B out un F p z zN a hm hmin hJ he he₁ heq hK
    hα hN ht hb hy hg h0 hdb hn hv hz hr hLow hG hB hGeom hState hForce ξ D E S
  let J := q.J p
  let r := m ^ power α
  let T := S/(ε*Real.sqrt J)
  let η := gradientUnits ε ξ
  let R := fun y => (ε*ε) • forcing e (zN y) - operator e (zN y) η
  let O := operator e ∘ zN
  let Fsrc := forcing e ∘ zN
  have hJp : 0 < J := hm.trans_le hmin
  have hG₀ := (abs_nonneg _).trans hG
  have hB₀ := (norm_nonneg _).trans hB
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hT : 0 ≤ T := div_nonneg hS (mul_nonneg he.le (Real.sqrt_nonneg _))
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hzn := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hTame := normalized_state_tame q F x N m ε U hm hmin hJ he he₁ hU hz hLow
  have hξ := gradient_units_endpoint_budget q F x N m ε U hm hJp.le hJ he he₁ hU
    (by omega) hz hLow
  have hη : ‖η‖ ≤ B*(ε*U) := by
    have hc := entrance_native_gradient_exact q t d₀ g x ht hb hy hg h0 hdb hn hv
    change physicalTiltedArrayCLM (g x) a (gradient z x) = ξ at hc
    unfold η
    rw [← hc,mask_units]
    exact ((physicalTiltedArrayCLM (g x) a).le_opNorm _).trans
      (mul_le_mul hB hξ.1 (norm_nonneg _) hB₀)
  have hscale (y : Point) : SmallFrozen.scaleQ ε (zN y) = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨u,v,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hReg : (symbols e).RegularAt (zN x) := hr.self_of_nhds
  have hRegP : (symbols q.e).RegularAt (z x) := by
    rw [heq,← hscale x]
    exact SmallFrozen.regular_scale hReg ε
  have hD : ContDiffAt ℝ ∞ (D ∘ z) x :=
    ((forcing_smooth hRegP).comp x hz).sub (((op_smooth hRegP).comp x hz).clm_apply contDiffAt_const)
  have hQ : ContDiffAt ℝ ∞ Fsrc x := (forcing_smooth hReg).comp x hzn
  have hO : ContDiffAt ℝ ∞ O x := (op_smooth hReg).comp x hzn
  have hR : ContDiffAt ℝ ∞ R x := (hQ.const_smul (ε*ε)).sub (hO.clm_apply contDiffAt_const)
  have hEq : (fun y => out ((D ∘ z) y)) =ᶠ[𝓝 x] fun y => un (R y) := by
    filter_upwards [hr] with y hy
    change out (forcing q.e (z y) - operator q.e (z y) ξ) =
      un ((ε*ε) • forcing e (zN y) - operator e (zN y) η)
    rw [heq,← hscale y,endpoint_forcing_all_units e (zN y) ε he.ne' hy,map_sub,hForce,
      central_covariance e (zN y) ε he.ne' hy,map_add,hGeom,hState]
    simp only [η,gradientUnits_central,centralInput,map_sub,map_add,map_smul]
  have hJet : out (jet α (D ∘ z) x) = un (jet α R x) := by
    have hh := (jet_congr hEq α).self_of_nhds
    rw [jet_linear hD out α,jet_linear hR un α] at hh
    exact hh
  have hRj : jet α R x = (ε*ε) • jet α Fsrc x - (jet α O x) η := by
    let U₀ : Rows →L[ℝ] Rows := (ε*ε) • ContinuousLinearMap.id ℝ Rows
    let V : (Grad Q →L[ℝ] Rows) →L[ℝ] Rows := ContinuousLinearMap.apply ℝ Rows η
    let W := -V
    change jet α (fun y => (ε*ε) • Fsrc y - O y η) x = _
    have hh : (fun y => (ε*ε) • Fsrc y - O y η) = fun y => U₀ (Fsrc y) + W (O y) := by
      funext y
      simp [U₀,W,V,sub_eq_add_neg]
    rw [hh]
    change jet α (fun y => (U₀ ∘ Fsrc) y + (W ∘ O) y) x = _
    rw [jet_add (U₀.contDiff.contDiffAt.comp x hQ) (W.contDiff.contDiffAt.comp x hO)]
    have hu : jet α (U₀ ∘ Fsrc) x = U₀ (jet α Fsrc x) := jet_linear hQ U₀ α
    have hw : jet α (W ∘ O) x = W (jet α O x) := jet_linear hO W α
    rw [hu,hw]
    simp [U₀,W,V,sub_eq_add_neg]
  have hQr := (hCompF hm (hmin.trans hJ) hT hzn hK hTame α hN hN).high hα
  have hOr := (hCompO hm (hmin.trans hJ) hT hzn hK hTame α hN hN).high hα
  have hRbound : r * ‖jet α R x‖ ≤ (CF+B*(CO*U))*(ε*T) := by
    rw [hRj]
    have hee : ε*ε ≤ ε := by simpa using mul_le_mul_of_nonneg_left he₁ he.le
    have q' : ‖(ε*ε) • jet α Fsrc x‖ ≤ ε*‖jet α Fsrc x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he.le he.le)]
      exact mul_le_mul_of_nonneg_right hee (norm_nonneg _)
    have o' : ‖(jet α O x) η‖ ≤ ‖jet α O x‖ * (B*(ε*U)) :=
      ((jet α O x).le_opNorm _).trans (mul_le_mul_of_nonneg_left hη (norm_nonneg _))
    calc
      _ ≤ r * (ε*‖jet α Fsrc x‖ + ‖jet α O x‖*(B*(ε*U))) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add q' o')) hr₀
      _ = ε*(r*‖jet α Fsrc x‖) + (B*(ε*U))*(r*‖jet α O x‖) := by ring
      _ ≤ ε*(CF*T) + (B*(ε*U))*(CO*T) :=
        add_le_add (mul_le_mul_of_nonneg_left hQr he.le)
          (mul_le_mul_of_nonneg_left hOr (by positivity))
      _ = _ := by ring
  have hb : ‖E‖ ≤ (G*‖un‖) * ‖jet α R x‖ := by
    change ‖g x • out (jet α (D ∘ z) x)‖ ≤ _
    rw [hJet,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul hG (un.le_opNorm _) (norm_nonneg _) hG₀
  have hT' : Real.sqrt J*(ε*T) = S := by
    dsimp only [T]
    have hne := (Real.sqrt_pos_of_pos hJp).ne'
    field_simp [he.ne',hne] <;> ring
  calc
    _ ≤ r*(Real.sqrt J*((G*‖un‖)*‖jet α R x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)) hr₀
    _ = (G*‖un‖*Real.sqrt J)*(r*‖jet α R x‖) := by ring
    _ ≤ (G*‖un‖*Real.sqrt J)*((CF+B*(CO*U))*(ε*T)) :=
      mul_le_mul_of_nonneg_left hRbound (by positivity)
    _ = (G*‖un‖*(CF+B*(CO*U)))*(Real.sqrt J*(ε*T)) := by ring
    _ = _ := by rw [hT']

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_endpoint_native_other_source

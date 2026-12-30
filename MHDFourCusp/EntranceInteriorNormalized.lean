import MHDFourCusp.EntranceTimeInterceptActual
import MHDFourCusp.RecoveryProductTerms

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy)
open scoped ContDiff

def inputUnits (ε : ℝ) : Q →L[ℝ] Q :=
  let tail := ContinuousLinearMap.snd ℝ State (Normal.Geometry (Fin 2) × (Normal.State (Fin 2) State))
  (ε • ContinuousLinearMap.fst ℝ State _).prod
    (((ε • ContinuousLinearMap.fst ℝ (Normal.Geometry (Fin 2)) (Normal.State (Fin 2) State)).comp tail).prod
      ((ContinuousLinearMap.snd ℝ (Normal.Geometry (Fin 2)) (Normal.State (Fin 2) State)).comp tail))

def gradientUnits (ε : ℝ) : Grad Q →L[ℝ] Grad Q :=
  ContinuousLinearMap.pi (fun i => (inputUnits ε).comp (ContinuousLinearMap.proj i))

@[simp] theorem inputUnits_apply (ε : ℝ) (w : Q) :
    inputUnits ε w = (ε • w.1, ε • w.2.1, w.2.2) := rfl

@[simp] theorem gradientUnits_apply (ε : ℝ) (ξ : Grad Q) (i : Index) :
    gradientUnits ε ξ i = inputUnits ε (ξ i) := rfl

theorem gradientUnits_central (ε : ℝ) (ξ : Grad Q) :
    gradientUnits ε ξ = centralInput ε ξ := by
  funext i
  simp only [gradientUnits_apply,inputUnits_apply,centralInput,geometryInput,residualInput,
    Pi.add_apply,Pi.smul_apply,Prod.smul_mk,Prod.mk_add_mk,add_zero,zero_add,smul_zero]

theorem mask_units (ε g : ℝ) (a : Fin 2 → ℝ) (ξ : Grad Q) :
    gradientUnits ε (physicalTiltedArrayCLM g a ξ) =
      physicalTiltedArrayCLM g a (gradientUnits ε ξ) := by
  rw [physicalTiltedArrayCLM_apply,physicalTiltedArrayCLM_apply]
  funext j
  simp only [physicalTiltedArray,gradientUnits_apply,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    Finset.sum_apply,map_add,map_smul,map_sub,map_sum,spatialMask,timeMask,sideMask,
    Pi.single_apply,Fin.sum_univ_two]
  split_ifs <;> simp_all

def tiltedCoeff (e : Eigen) (p : InterceptParam) : Grad Q →L[ℝ] Rows :=
  (operator e p.1).comp (physicalTiltedArrayCLM p.2.1 p.2.2)

theorem tiltedCoeff_smooth (e : Eigen) (p : InterceptParam)
    (hr : (symbols e).RegularAt p.1) (hg : p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (tiltedCoeff e) p := by
  unfold tiltedCoeff
  apply ((op_smooth hr).comp p contDiffAt_fst).clm_comp
  unfold physicalTiltedArrayCLM
  exact contDiffAt_const.add ((contDiffAt_snd.fst.inv hg).smul
    (contDiffAt_const.sub (ContDiffAt.sum fun i _ =>
      ((contDiffAt_pi.mp contDiffAt_snd.snd) i).smul contDiffAt_const)))

def fineTestMap (c : SmallFrozen.Coeff) : Rows →L[ℝ] TestBlock :=
  (frozenFineCLM c).comp fine

@[simp] theorem fineTestMap_apply (c : SmallFrozen.Coeff) (r : Rows) :
    fineTestMap c r = frozenFineTest c r := frozenFineCLM_apply c r

theorem fine_tilted_coeff_scale (e : Eigen) (c : SmallFrozen.Coeff)
    (p : InterceptParam) (ε : ℝ) (he : ε ≠ 0)
    (hr : (symbols e).RegularAt p.1) :
    (fineTestMap (SmallFrozen.scaleCoeff ε c)).comp (tiltedCoeff (e.scaled ε) (physicalIntercept ε p)) =
      ((fineTestMap c).comp (tiltedCoeff e p)).comp (gradientUnits ε) := by
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [ContinuousLinearMap.comp_apply,fineTestMap_apply,tiltedCoeff,physicalIntercept]
  rw [central_frozen_value e c _ ε he hr,← gradientUnits_central,mask_units]

/-- Move a fixed output test and a fixed input change across the whole
interior ordered Leibniz sum, including multiplicities. -/
theorem interior_linear_maps
    {E G F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : Point → E →L[ℝ] F) (B : Point → G →L[ℝ] H) (Y : Point → E) (x : Point)
    (M : F →L[ℝ] H) (L : E →L[ℝ] G) (α : Word)
    (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x)
    (hY : ContDiffAt ℝ ∞ Y x)
    (h : (fun y => M.comp (A y)) =ᶠ[𝓝 x] (fun y => (B y).comp L)) :
    M (interior 2 α A Y x) = interior 2 α B (L ∘ Y) x := by
  let Fout := (ContinuousLinearMap.compL ℝ E F H) M
  let Fin := (ContinuousLinearMap.compL ℝ E G H).flip L
  have hjet (β : Word) :
      M.comp (jet β A x) = (jet β B x).comp L := by
    have he : (Fout ∘ A) =ᶠ[𝓝 x] (Fin ∘ B) := h
    have hj := (jet_congr he β).self_of_nhds
    change jet β (fun y => Fout (A y)) x = jet β (fun y => Fin (B y)) x at hj
    rw [jet_linear hA Fout β,jet_linear hB Fin β] at hj
    exact hj
  unfold interior
  rw [map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  by_cases hs : s.2 = []
  · simp [hs]
  · simp only [Function.comp_apply,if_neg hs]
    have hu : jet s.2 (L ∘ Y) x = L (jet s.2 Y x) := jet_linear hY L s.2
    rw [hu]
    exact DFunLike.congr_fun (hjet s.1) (jet s.2 Y x)

/-- The actual upper-order interior fine rows, with the same frozen
test used by the signed divergence, reduce to the normalized
coefficient and a derivative of the amplitude-scaled packed state. -/
theorem entrance_interior_normalized
    (q : Chart) (e : Eigen) (c : SmallFrozen.Coeff)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (ε : ℝ) (he : 0 < ε)
    (heq : q.e = e.scaled ε)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let θ : Point → InterceptParam := fun y =>
      (LowerMatrix.normalized ε (z y),g y,fun i => t y * D (dy i) g y)
    let Y := fun y => ε • (θ y).1
    let A := entrancePressureOperator q t d₀ g
    let B := tiltedCoeff e ∘ θ
    frozenFineTest (SmallFrozen.scaleCoeff ε c) (interior 2 α A (gradient z) x) =
      frozenFineTest c (interior 2 α B (gradient Y) x) := by
  intro F z θ Y A B
  let out := fineTestMap (SmallFrozen.scaleCoeff ε c)
  let un := fineTestMap c
  let L := gradientUnits ε
  have hθ : ContDiffAt ℝ ∞ θ x :=
    ((LowerMatrix.normalized_smooth ε).contDiffAt.comp x hq).prodMk
      (hg.prodMk (contDiffAt_pi.mpr ha))
  have hA := entrance_pressure_operator_smooth q t d₀ g x h hq hg hgn ha
  have hB := (tiltedCoeff_smooth e (θ x) hr.self_of_nhds hgn).comp x hθ
  have hε (y : Point) : SmallFrozen.scaleQ ε (θ y).1 = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨v,k,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have heq₁ : (fun y => out.comp (A y)) =ᶠ[𝓝 x] (fun y => (un.comp (B y)).comp L) := by
    filter_upwards [hr] with y hy
    have hh := fine_tilted_coeff_scale e c (θ y) ε he.ne' hy
    change out.comp ((operator (e.scaled ε) (SmallFrozen.scaleQ ε (θ y).1)).comp
      (physicalTiltedArrayCLM (θ y).2.1 (θ y).2.2)) = (un.comp (B y)).comp L at hh
    rw [hε y,← heq] at hh
    exact hh
  have hY : (inputUnits ε ∘ z) = Y := by
    funext y
    change inputUnits ε (z y) = ε • LowerMatrix.normalized ε (z y)
    rcases z y with ⟨v,k,w⟩
    simp [inputUnits_apply,LowerMatrix.normalized,smul_smul,he.ne']
  have hYs : ContDiffAt ℝ ∞ Y x := by
    rw [← hY]
    exact (inputUnits ε).contDiff.contDiffAt.comp x hq
  have hgrad (γ : Word) : jet γ (L ∘ gradient z) x = jet γ (gradient Y) x := by
    change jet γ (fun y => L (gradient z y)) x = _
    rw [jet_linear (gradient_smooth hq) L γ]
    funext i
    change inputUnits ε (jet γ (gradient z) x i) = jet γ (gradient Y) x i
    rw [jet_gradient hq,jet_gradient hYs, ← jet_cons i γ z, ← jet_cons i γ Y]
    have hj : jet (i :: γ) Y x = inputUnits ε (jet (i :: γ) z x) := by
      rw [← hY]
      exact jet_linear hq (inputUnits ε) _
    exact hj.symm
  have hCov := interior_linear_maps A (fun y => un.comp (B y)) (gradient z) x out L α
    hA (contDiffAt_const.clm_comp hB) (gradient_smooth hq) heq₁
  have hUndo := interior_linear_maps B (fun y => un.comp (B y)) (gradient Y) x un
      (ContinuousLinearMap.id ℝ (Grad Q)) α hB (contDiffAt_const.clm_comp hB) (gradient_smooth hYs)
      (Eventually.of_forall fun _ => (ContinuousLinearMap.comp_id _).symm)
  change out (interior 2 α A (gradient z) x) = un (interior 2 α B (gradient Y) x)
  rw [hCov,hUndo]
  change interior 2 α (fun y => un.comp (B y)) (L ∘ gradient z) x =
    interior 2 α (fun y => un.comp (B y)) (gradient Y) x
  unfold interior
  congr 1
  apply List.map_congr_left
  intro s _
  rw [hgrad s.2]

/-- The bound for the normalized coefficient is obtained by smooth
composition on the fixed regular compact set. The state factor is
exactly ε times the first component of its normalized parameter,
not a raw unscaled derivative. -/
theorem normalized_interior_compact (e : Eigen) (N : ℕ) (U : ℝ) {K : Set InterceptParam}
    (hK : IsCompact K) (hU : 0 ≤ U)
    (hr : ∀ y ∈ K, (symbols e).RegularAt y.1) (hg : ∀ y ∈ K, y.2.1 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : Point → InterceptParam) (x : Point) (α : Word) (m T ε : ℝ),
      0 < m → m ≤ 1 → 0 ≤ T → 0 ≤ ε → ContDiffAt ℝ ∞ θ x → θ x ∈ K →
      Tame N m T U θ x → α.length ≤ N → 1 ≤ power α →
      m ^ (power α - 3/5) * ‖interior 2 α (tiltedCoeff e ∘ θ)
        (gradient (fun y => ε • (θ y).1)) x‖ ≤ (2:ℝ)^N * (C*(ε*U)) * T := by
  obtain ⟨C,hC,hCθ⟩ := composition N N hK hU
    (fun y hy => tiltedCoeff_smooth e y (hr y hy) (hg y hy))
  refine ⟨C,hC,?_⟩
  intro θ x α m T ε hm hm₁ hT he hθ hx hθt hα hp
  let L : InterceptParam →L[ℝ] Q := ε • ContinuousLinearMap.fst ℝ Q (ℝ × (Fin 2 → ℝ))
  let Y := L ∘ θ
  have hY : ContDiffAt ℝ ∞ Y x := L.contDiff.contDiffAt.comp x hθ
  have hYt : Tame N m T (ε*U) Y x := by
    intro β hβ
    have h := hθt β hβ
    have hj : ‖jet β Y x‖ ≤ ε * ‖jet β θ x‖ := by
      change ‖jet β (fun y => L (θ y)) x‖ ≤ _
      rw [jet_linear hθ L]
      change ‖ε • (jet β θ x).1‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_left (norm_fst_le _) he
    constructor
    · intro hs
      calc
        _ ≤ m ^ low β * (ε * ‖jet β θ x‖) := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hm.le _)
        _ = ε * (m ^ low β * ‖jet β θ x‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h.sup hs) he
    · intro hs
      calc
        _ ≤ m ^ power β * (ε * ‖jet β θ x‖) := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hm.le _)
        _ = ε * (m ^ power β * ‖jet β θ x‖) := by ring
        _ ≤ ε*(U*T) := mul_le_mul_of_nonneg_left (h.high hs) he
        _ = _ := by ring
  have ht : Tame N m T C (tiltedCoeff e ∘ θ) x :=
    fun β hβ => hCθ hm hm₁ hT hθ hx hθt β hβ hβ
  exact interior_bound hm hm₁ hT (mul_nonneg he hU) hC hY hYt ht hα hp

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.interior_linear_maps

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_interior_normalized
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.normalized_interior_compact

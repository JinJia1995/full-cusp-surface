import MHDFourCusp.TiltedLowerQ0Singleton
import MHDFourCusp.EntranceEndpointLinear
import MHDFourCusp.SmallFrozenForcing

/-! Normalize the ordinary part of the native endpoint as a combined
forcing-minus-operator rather than bounding its two terms separately. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section

namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Eigen Chart Axis D dy db)
open Divergence (dt)
open scoped ContDiff
open SmallFrozen (scaleQ scaleCoeff scaleModel)

private theorem ordinary_sigmaU_units {ε : ℝ} (he : ε ≠ 0)
    (c : SmallFrozen.Coeff) (m : SmallFrozen.Model) (v : State) :
    Normal.sigmaU (scaleCoeff ε c) (scaleModel ε m) (ε • v) = ε * Normal.sigmaU c m v := by
  simp only [Normal.sigmaU,scaleCoeff,scaleModel,Pi.smul_apply,map_smul,
    ContinuousLinearMap.smul_apply,← Finset.smul_sum,← smul_add,smul_eq_mul,
    mul_inv_cancel_left₀ he,mul_neg]

/-- The true rough wave forcing is quadratic in the physical amplitude;
the scalar slope forcing has one amplitude, supplied again by V in
the frozen projected row. -/
theorem ordinary_wave_forcing_units (e : Eigen) (z : Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : (symbols e).RegularAt z) (i : Fin 2) :
    StripNorm.Frozen.waveForcing (symbols (e.scaled ε)) (scaleQ ε z) i =
      (ε*ε) • StripNorm.Frozen.waveForcing (symbols e) z i := by
  unfold StripNorm.Frozen.waveForcing
  rw [SmallFrozen.coeff_scale he hr, SmallFrozen.model_scale hr]
  let c := (symbols e).coeff z
  let m := (symbols e).model z
  have hW : (scaleModel ε m).W i = ε • m.W i := rfl
  have hF : (scaleCoeff ε c).R + (scaleCoeff ε c).J • (scaleCoeff ε c).V =
      ε • (c.R + c.J • c.V) := by
    change ε • c.R + c.J • ε • c.V = _
    rw [smul_add, smul_comm c.J ε]
  change (-((scaleModel ε m).MU ((scaleModel ε m).W i) (scaleCoeff ε c).V) -
      (∑ j, (scaleModel ε m).DU j ((scaleModel ε m).W i) ((scaleModel ε m).W j)) -
      Normal.sigmaU (scaleCoeff ε c) (scaleModel ε m) ((scaleModel ε m).W i) •
        ((scaleCoeff ε c).R + (scaleCoeff ε c).J • (scaleCoeff ε c).V)) = _
  rw [hF, hW, ordinary_sigmaU_units he]
  simp only [scaleModel,scaleCoeff,Pi.smul_apply,map_smul,ContinuousLinearMap.smul_apply,
    smul_add,smul_sub,smul_neg,← Finset.smul_sum,smul_smul]
  simp only [c,m]
  module


theorem ordinary_forcing_units (e : Eigen) (c₀ : SmallFrozen.Coeff) (z : Q) (ε : ℝ)
    (he : ε ≠ 0) (hr : (symbols e).RegularAt z) :
    ordinaryQ0CLM (scaleCoeff ε c₀) (forcing (e.scaled ε) (scaleQ ε z)) =
      (ε*ε) • ordinaryQ0CLM c₀ (forcing e z) := by
  have hk (i : Fin 2) :
      (StripNorm.Frozen.forcing (symbols (e.scaled ε)) (scaleQ ε z)).2.2 i =
        ε * (StripNorm.Frozen.forcing (symbols e) z).2.2 i :=
    congrArg (fun r : Block => r.2.2 i) (SmallFrozen.forcing_scale he hr)
  have hC (i : Fin 2) : (scaleCoeff ε c₀).C i = c₀.C i := rfl
  simp only [ordinaryQ0CLM_apply, forcing, extract, StripNorm.Frozen.roughForcing,
    Column.Coeff.ehat, ordinary_wave_forcing_units e z ε he hr, hk, hC, ← Finset.smul_sum]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [scaleCoeff, ← map_smul, smul_sub, smul_smul]
  apply congrArg (c₀.C i)
  module

theorem ordinary_endpoint_value_units (e : Eigen) (c₀ : SmallFrozen.Coeff) (z : Q) (ε : ℝ)
    (he : ε ≠ 0) (hr : (symbols e).RegularAt z) (ξ : Grad Q) :
    ordinaryQ0CLM (scaleCoeff ε c₀)
        (forcing (e.scaled ε) (scaleQ ε z) - operator (e.scaled ε) (scaleQ ε z) ξ) =
      ordinaryQ0CLM c₀ ((ε*ε) • forcing e z - operator e z (gradientUnits ε ξ)) := by
  simp only [map_sub,ordinary_forcing_units e c₀ z ε he hr, map_smul]
  rw [central_covariance e z ε he hr, map_add, ordinary_units_geometry, ordinary_units_state c₀ ε he,
    gradientUnits_central]
  simp only [centralInput,map_add,map_smul]

/-- Transfer the combined native endpoint jets on the actual cut to the
normalized residual without differentiating the frozen native gradient. -/
theorem ordinary_endpoint_native_units (q : Chart) (e : Eigen)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (ε : ℝ) (he : ε ≠ 0) (heq : q.e = e.scaled ε)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let ξ := gradient (state q) p
    let c₀ := (symbols e).coeff (zN x)
    let E := fun w => forcing q.e w - operator q.e w ξ
    let EN := fun w => (ε*ε) • forcing e w - operator e w (gradientUnits ε ξ)
    ordinaryQ0CLM (Top.c q p) (jet α (E ∘ z) x) =
      ordinaryQ0CLM c₀ (jet α (EN ∘ zN) x) := by
  intro F p z zN ξ c₀ E EN
  have hc := Top.ordinary_cut_coeff q p e ε he heq hr.self_of_nhds
  change Top.c q p = scaleCoeff ε c₀ at hc
  have hnorm : ContDiffAt ℝ ∞ zN x :=
    (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hphysical : (symbols q.e).RegularAt (z x) := by
    have h := SmallFrozen.regular_scale hr.self_of_nhds ε
    rw [← heq] at h
    have heps : scaleQ ε (zN x) = z x := by
      change scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
      rcases z x with ⟨u,k,w⟩
      simp [scaleQ,LowerMatrix.normalized,smul_smul,he]
    exact heps ▸ h
  have hE : ContDiffAt ℝ ∞ (E ∘ z) x := by
    exact ((forcing_smooth hphysical).comp x hz).sub
      (((op_smooth hphysical).comp x hz).clm_apply contDiffAt_const)
  have hEN : ContDiffAt ℝ ∞ (EN ∘ zN) x := by
    exact (((forcing_smooth hr.self_of_nhds).comp x hnorm).const_smul (ε*ε)).sub
      (((op_smooth hr.self_of_nhds).comp x hnorm).clm_apply contDiffAt_const)
  have hGerm : (ordinaryQ0CLM (Top.c q p) ∘ E ∘ z) =ᶠ[𝓝 x]
      (ordinaryQ0CLM c₀ ∘ EN ∘ zN) := by
    filter_upwards [hr] with y hy
    have hεz : scaleQ ε (zN y) = z y := by
      change scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
      rcases z y with ⟨u,k,w⟩
      simp [scaleQ,LowerMatrix.normalized,smul_smul,he]
    have hh := ordinary_endpoint_value_units e c₀ (zN y) ε he hy ξ
    rw [hεz, ← heq, ← hc] at hh
    exact hh
  have heq' := (jet_congr hGerm α).self_of_nhds
  change jet α (fun y => ordinaryQ0CLM (Top.c q p) ((E ∘ z) y)) x =
    jet α (fun y => ordinaryQ0CLM c₀ ((EN ∘ zN) y)) x at heq'
  rw [jet_linear hE (ordinaryQ0CLM (Top.c q p)) α,
    jet_linear hEN (ordinaryQ0CLM c₀) α] at heq'
  exact heq'

/-- In the actual ordinary q₀ endpoint, use the combined normalized
native residual. All clock-derivative hits remain in the separate
ordered sum, with the same one outer lapse. -/
theorem entrance_ordinary_endpoint_units
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) (ε : ℝ)
    (he : ε ≠ 0) (heq : q.e = e.scaled ε)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ ∞ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let ξ := gradient z x
    let O := operator q.e ∘ z
    let b := fun y => physicalTiltedArrayCLM (g y) (fun i => t y * D (dy i) g y) ξ
    let EN := fun w => (ε*ε) • forcing e w -
      operator e w (gradientUnits ε (gradient (state q) p))
    let out := ordinaryQ0CLM (Top.c q p)
    let outN := ordinaryQ0CLM ((symbols e).coeff (zN x))
    out (g x • (jet α (forcing q.e ∘ z) x - jet α (entrancePressureOperator q t d₀ g) x ξ)) =
      g x • outN (jet α (EN ∘ zN) x) - g x • out (interior 0 α O b x) := by
  intro F p z zN ξ O b EN out outN
  have hE := entrance_endpoint_native q t d₀ g x α ht hb hy hg h0 hgb hn h hz ha
  change jet α (forcing q.e ∘ z) x - jet α (entrancePressureOperator q t d₀ g) x ξ = _ at hE
  rw [hE]
  simp only [map_smul,map_sub,smul_sub]
  have hu := ordinary_endpoint_native_units q e t d₀ g x α ε he heq hz hr
  change out (jet α _ x) = outN (jet α (EN ∘ zN) x) at hu
  rw [hu]


/-- After combining the native forcing and operator at the fixed gradient,
one amplitude pays for the normalized high jet. The source gains no
additional inverse power of the minimum spacing. The only gradient
input is the low, amplitude-scaled native gradient at this cut. -/
theorem ordinary_endpoint_native_paid (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hK : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ v ∈ K, (symbols e).RegularAt v) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε G : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let ξ := gradient (state q) p
    0 < m → m ≤ q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    0 < α.length → α.length ≤ N → zN x ∈ K →
    ContDiffAt ℝ ∞ z x → (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    ‖gradientUnits ε ξ‖ ≤ ε*U → |g x| ≤ G →
    let E := fun w => forcing q.e w - operator q.e w ξ
    let out := ordinaryQ0CLM (Top.c q p)
    let outN := ordinaryQ0CLM ((symbols e).coeff (zN x))
    m ^ power α * (Real.sqrt (q.J p) * ‖g x • out (jet α (E ∘ z) x)‖) ≤
      G * ‖outN‖ * C * pulledScaledSize q F ε N m x := by
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  obtain ⟨C₁,hC₁,hF⟩ := composition N N hK hU₀
    (fun v hv => forcing_smooth (hrK v hv))
  obtain ⟨C₂,hC₂,hA⟩ := composition N N hK hU₀
    (fun v hv => op_smooth (hrK v hv))
  let C := C₁+C₂*U
  have hC : 0 ≤ C := add_nonneg hC₁ (mul_nonneg hC₂ hU₀)
  refine ⟨C,hC,?_⟩
  intro q t d₀ g x α m ε G F p z zN ξ hm hmin hJ he he₁ heq ha hN hx hZ hr hLow hGrad hG E out outN
  let J := q.J p
  let S := pulledScaledSize q F ε N m x
  let T := S / (ε * Real.sqrt J)
  let r := m ^ power α
  let ev := ContinuousLinearMap.apply ℝ Rows (gradientUnits ε ξ)
  let EN := fun w => (ε*ε) • forcing e w - operator e w (gradientUnits ε ξ)
  have hT : 0 ≤ T := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg he.le (Real.sqrt_nonneg _))
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hG₀ : 0 ≤ G := (abs_nonneg _).trans hG
  have hnorm : ContDiffAt ℝ ∞ zN x :=
    (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hZ
  have hTame : Tame N m T U zN x :=
    normalized_state_tame q F x N m ε U hm hmin hJ he he₁ hU hZ hLow
  have hFj : r * ‖jet α (forcing e ∘ zN) x‖ ≤ C₁*T :=
    (hF hm (hmin.trans hJ) hT hnorm hx hTame α hN hN).high ha
  have hAj : r * ‖jet α (operator e ∘ zN) x‖ ≤ C₂*T :=
    (hA hm (hmin.trans hJ) hT hnorm hx hTame α hN hN).high ha
  have hval := ordinary_endpoint_native_units q e t d₀ g x α ε he.ne' heq hZ hr
  change out (jet α (E ∘ z) x) = outN (jet α (EN ∘ zN) x) at hval
  have hSF := (forcing_smooth (hrK _ hx)).comp x hnorm
  have hSA := (op_smooth (hrK _ hx)).comp x hnorm
  let A := ((ε*ε) • ContinuousLinearMap.id ℝ Rows)
  let B := -ev
  have hjet : jet α (EN ∘ zN) x =
      (ε*ε) • jet α (forcing e ∘ zN) x -
        (jet α (operator e ∘ zN) x) (gradientUnits ε ξ) := by
    change jet α (fun y => (A ∘ (forcing e ∘ zN)) y + (B ∘ (operator e ∘ zN)) y) x = _
    rw [jet_add (A.contDiff.contDiffAt.comp x hSF) (B.contDiff.contDiffAt.comp x hSA)]
    change jet α (fun y => A ((forcing e ∘ zN) y)) x +
      jet α (fun y => B ((operator e ∘ zN) y)) x = _
    rw [jet_linear hSF A, jet_linear hSA B]
    simp only [A,B,ev,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.neg_apply,ContinuousLinearMap.apply_apply,sub_eq_add_neg]
  have hb : r * ‖jet α (EN ∘ zN) x‖ ≤ ε*(C*T) := by
    rw [hjet]
    calc
      _ ≤ r * (‖(ε*ε) • jet α (forcing e ∘ zN) x‖ +
          ‖jet α (operator e ∘ zN) x (gradientUnits ε ξ)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr₀
      _ ≤ r * ((ε*ε)*‖jet α (forcing e ∘ zN) x‖ +
          ‖jet α (operator e ∘ zN) x‖ * ‖gradientUnits ε ξ‖) := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he.le he.le)]
        exact mul_le_mul_of_nonneg_left (add_le_add_left ((jet α (operator e ∘ zN) x).le_opNorm _) _) hr₀
      _ = ε * ((ε * (r * ‖jet α (forcing e ∘ zN) x‖)) +
          (r * ‖jet α (operator e ∘ zN) x‖) *
            (‖gradientUnits ε ξ‖/ε)) := by field_simp [he.ne'] <;> ring
      _ ≤ ε * ((C₁*T)+(C₂*T)*U) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_right he₁ (mul_nonneg hr₀ (norm_nonneg _))).trans_eq
            (one_mul _ ) |>.trans hFj
        · exact mul_le_mul hAj ((div_le_iff₀ he).2 (hGrad.trans_eq (mul_comm ε U)))
            (div_nonneg (norm_nonneg _) he.le) (mul_nonneg hC₂ hT)
      _ = _ := by dsimp [C]; ring
  have hres : ‖g x • out (jet α (E ∘ z) x)‖ ≤ G * (‖outN‖ * ‖jet α (EN ∘ zN) x‖) := by
    rw [hval,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hG (outN.le_opNorm _) (norm_nonneg _) hG₀
  have hJT : Real.sqrt J * (ε*T) = S := by
    have hroot := Real.sqrt_ne_zero'.mpr (hm.trans_le hmin)
    dsimp [T]
    field_simp [he.ne',hroot] <;> ring
  change r * (Real.sqrt J * _) ≤ G * ‖outN‖ * C * S
  calc
    _ ≤ r * (Real.sqrt J * (G * (‖outN‖ * ‖jet α (EN ∘ zN) x‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres (Real.sqrt_nonneg _)) hr₀
    _ = (G*‖outN‖*Real.sqrt J) * (r * ‖jet α (EN ∘ zN) x‖) := by ring
    _ ≤ (G*‖outN‖*Real.sqrt J) * (ε*(C*T)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (G*‖outN‖*C) * (Real.sqrt J * (ε*T)) := by ring
    _ = _ := by rw [hJT]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

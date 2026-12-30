import MHDFourCusp.TiltedLowerQ0EndpointUnits

/-! The endpoint terms with a positive derivative on the actual affine
clock; separate the case where the state coefficient receives no hit. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db)
open Divergence (dt)
open scoped ContDiff

private theorem ordinary_interior_zero_linear
    {E G F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : Point → E →L[ℝ] F) (B : Point → G →L[ℝ] H) (Y : Point → E) (x : Point)
    (M : F →L[ℝ] H) (L : E →L[ℝ] G) (α : Word)
    (hA : ContDiffAt ℝ ∞ A x) (hB : ContDiffAt ℝ ∞ B x)
    (hY : ContDiffAt ℝ ∞ Y x)
    (h : (fun y => M.comp (A y)) =ᶠ[𝓝 x] (fun y => (B y).comp L)) :
    M (interior 0 α A Y x) = interior 0 α B (L ∘ Y) x := by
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

/-- The actual clock coefficients as a map on the cut gradient. -/
def endpointClockMap (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (y : Point) : Grad Q →L[ℝ] Grad Q :=
  physicalTiltedArrayCLM (g y) (fun i => t y * D (dy i) g y)

theorem endpointClockMap_smooth (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (x : Point)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x) :
    ContDiffAt ℝ ∞ (endpointClockMap t g) x := by
  unfold endpointClockMap physicalTiltedArrayCLM
  exact contDiffAt_const.add ((hg.inv hgn).smul (contDiffAt_const.sub
      (ContDiffAt.sum fun i _ => (ha i).smul contDiffAt_const)))

/-- Transfer the entire projected clock-endpoint sum to the normalized
operator and the scale-corrected fixed *cut* gradient. -/
theorem ordinary_endpoint_clock_units
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) (ε : ℝ) (he : ε ≠ 0)
    (heq : q.e = e.scaled ε) (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let ξ := gradient z x
    let O := operator q.e ∘ z
    let ON := operator e ∘ zN
    let b := fun y => endpointClockMap t g y ξ
    let bN := fun y => endpointClockMap t g y (gradientUnits ε ξ)
    let out := ordinaryQ0CLM (Top.c q p)
    let outN := ordinaryQ0CLM ((symbols e).coeff (zN x))
    out (interior 0 α O b x) = outN (interior 0 α ON bN x) := by
  intro F p z zN ξ O ON b bN out outN
  let L := gradientUnits ε
  let c₁ := (symbols e).coeff (zN x)
  have hc := Top.ordinary_cut_coeff q p e ε he heq hr.self_of_nhds
  change Top.c q p = SmallFrozen.scaleCoeff ε c₁ at hc
  have hO := (op_smooth h.regular).comp x hz
  have hzN := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hON := (op_smooth hr.self_of_nhds).comp x hzN
  have hb := (endpointClockMap_smooth t g x hg hgn ha).clm_apply (contDiffAt_const (c := ξ))
  have hbN : ContDiffAt ℝ ∞ bN x := (endpointClockMap_smooth t g x hg hgn ha).clm_apply contDiffAt_const
  have heq₁ : (fun y => out.comp (O y)) =ᶠ[𝓝 x] (fun y => (outN.comp (ON y)).comp L) := by
    filter_upwards [hr] with y hy
    apply ContinuousLinearMap.ext
    intro v
    have hzε : SmallFrozen.scaleQ ε (zN y) = z y := by
      change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
      rcases z y with ⟨u,k,w⟩
      simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he]
    change ordinaryQ0CLM (Top.c q p) (operator q.e (z y) v) =
      ordinaryQ0CLM c₁ (operator e (zN y) (gradientUnits ε v))
    rw [hc,heq,← hzε,central_covariance e (zN y) ε he hy, map_add,
      ordinary_units_geometry,ordinary_units_state c₁ ε he,gradientUnits_central]
    simp only [centralInput,map_add,map_smul]
  have hclock : L ∘ b = bN := by
    funext y
    exact mask_units ε (g y) (fun i => t y * D (dy i) g y) ξ
  have hCov := ordinary_interior_zero_linear O (fun y => outN.comp (ON y)) b x out L α
    hO (contDiffAt_const.clm_comp hON) hb heq₁
  have hUndo := ordinary_interior_zero_linear ON (fun y => outN.comp (ON y)) bN x outN
    (ContinuousLinearMap.id ℝ (Grad Q)) α hON (contDiffAt_const.clm_comp hON) hbN
    (Eventually.of_forall fun _ => (ContinuousLinearMap.comp_id _).symm)
  rw [hclock] at hCov
  exact hCov.trans hUndo.symm

theorem endpoint_cut_gradient_weak (q : Chart) (F : Point → Point) (x : Point)
    (N : ℕ) (m ε : ℝ) (hm : 0 < m) (hJ : 0 ≤ q.J (F x)) (hJ₁ : q.J (F x) ≤ 1)
    (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hN : 1 ≤ N) :
    Real.sqrt (q.J (F x)) * ‖gradientUnits ε (gradient (state q ∘ F) x)‖ ≤
      pulledScaledSize q F ε N m x := by
  apply weighted_pi _ (Real.sqrt_nonneg _)
  intro i
  have hword : power [i] = 0 := by
    rw [power_eq,max_eq_left]
    have hh := degree_hi [i]
    norm_num at hh
    linarith only [hh]
  have hb := (pulled_scaled_geometry_and_state q F ε x hm hJ hJ₁
    (α := [i]) (by simp) (by simpa using hN)).2
  rw [hword,Real.rpow_zero,one_mul] at hb
  rw [gradientUnits_apply]
  have hjet : gradient (state q ∘ F) x i = pulledStateJet q F [i] x := by
    rfl
  rw [hjet]
  exact (mul_le_mul_of_nonneg_left (inputUnits_norm ε he he₁ _) (Real.sqrt_nonneg _)).trans hb


open Cusp.Commutator (splits)

/-- Pay the clock part of the actual endpoint in the ordinary projection.
Every surviving term hits the clock. When the operator word is empty
we keep the first cut gradient in the energy, not merely in a supremum
bound. Otherwise the high normalized coefficient is paid by that energy. -/
theorem ordinary_endpoint_clock_paid (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hK : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ v ∈ K, (symbols e).RegularAt v) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε Γ G : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let ξ := gradient z x
    0 < m → m ≤ q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    0 < α.length → α.length ≤ N → zN x ∈ K →
    PressureWord.Smooth q p → ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x → g x ≠ 0 →
    (∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    ‖gradientUnits ε ξ‖ ≤ ε*U → |g x| ≤ G → 0 ≤ Γ →
    (∀ γ : Word, γ.length ≤ N → γ ≠ [] → ‖jet γ (endpointClockMap t g) x‖ ≤ Γ) →
    let out := ordinaryQ0CLM (Top.c q p)
    let outN := ordinaryQ0CLM ((symbols e).coeff (zN x))
    let b := fun y => endpointClockMap t g y ξ
    let E := g x • out (interior 0 α (operator q.e ∘ z) b x)
    m ^ power α * (Real.sqrt (q.J p) * ‖E‖) ≤
      G * ‖outN‖ * ((2:ℝ)^N * (Γ*C*U)) * pulledScaledSize q F ε N m x := by
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  obtain ⟨C,hC,hA⟩ := composition N N hK hU₀
    (fun v hv => op_smooth (hrK v hv))
  refine ⟨C,hC,?_⟩
  intro q t d₀ g x α m ε Γ G F p z zN ξ hm hmin hJ he he₁ heq ha hN hx hq hz hg hgn
    hsl hr hLow hGrad hG hΓ hClock out outN b E
  let J := q.J p
  let S := pulledScaledSize q F ε N m x
  let σ := Real.sqrt J
  let T := S / (ε * σ)
  let r := m ^ power α
  let H := gradientUnits ε ξ
  let O := operator e ∘ zN
  let B := endpointClockMap t g
  let bN := fun y => B y H
  have hG₀ : 0 ≤ G := (abs_nonneg _).trans hG
  have hT : 0 ≤ T := div_nonneg (Real.sqrt_nonneg _) (mul_nonneg he.le (Real.sqrt_nonneg _))
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hnorm : ContDiffAt ℝ ∞ zN x :=
    (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hTame : Tame N m T U zN x :=
    normalized_state_tame q F x N m ε U hm hmin hJ he he₁ hU hz hLow
  have hσH : σ * ‖H‖ ≤ S :=
    endpoint_cut_gradient_weak q F x N m ε hm (hm.le.trans hmin) hJ he.le he₁ (by omega)
  have hσT : σ * (ε*T) = S := by
    have hroot := Real.sqrt_ne_zero'.mpr (hm.trans_le hmin)
    dsimp [T,σ]
    field_simp [he.ne',hroot] <;> ring
  have hBS := endpointClockMap_smooth t g x hg hgn hsl
  have hb (γ : Word) (hγN : γ.length ≤ N) (hγ : γ ≠ []) :
      ‖jet γ bN x‖ ≤ Γ * ‖H‖ := by
    change ‖jet γ (fun y => B y H) x‖ ≤ _
    have heval := jet_linear hBS (ContinuousLinearMap.apply ℝ (Grad Q) H) γ
    change jet γ (fun y => B y H) x = jet γ B x H at heval
    rw [heval]
    exact ((jet γ B x).le_opNorm H).trans
      (mul_le_mul_of_nonneg_right (hClock γ hγN hγ) (norm_nonneg _))
  let term : Word × Word → Rows := fun s =>
    if s.2 = [] then 0 else jet s.1 O x (jet s.2 bN x)
  have hC₀ : 0 ≤ Γ*C*U*S := by positivity
  have hterm (β γ : Word) (hs : (β,γ) ∈ splits 0 α) :
      r * ‖σ • term (β,γ)‖ ≤ Γ*C*U*S := by
    by_cases hγ : γ = []
    · simpa only [term,hγ,if_pos,smul_zero,norm_zero,mul_zero] using hC₀
    have hlen := (Commutator.order_of_split hs).2
    have hbN' := hb γ (by omega) hγ
    have hβN : β.length ≤ N := by omega
    have hAβ := hA hm (hmin.trans hJ) hT hnorm hx hTame β hβN hβN
    simp only [term,hγ,if_false,norm_smul,Real.norm_eq_abs,abs_of_nonneg hσ]
    have hterm0 : ‖jet β O x (jet γ bN x)‖ ≤ ‖jet β O x‖ * (Γ*‖H‖) :=
      ((jet β O x).le_opNorm _).trans (mul_le_mul_of_nonneg_left hbN' (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm0 hσ) hr₀).trans ?_
    by_cases hβ : β = []
    · subst β
      have hval : ‖jet [] O x‖ ≤ C := by
        have he : low [] = 0 := by norm_num [low,degree,Weights.degree]
        simpa only [he,Real.rpow_zero,one_mul] using hAβ.sup (by simp)
      have hr₁ : r ≤ 1 := Real.rpow_le_one (hm.le) (hmin.trans hJ) (power_nonneg α)
      calc
        _ = r * ‖jet [] O x‖ * Γ * (σ*‖H‖) := by ring
        _ ≤ 1 * C * Γ * S := by gcongr
        _ ≤ _ := by
          rw [one_mul]
          calc
            _ = Γ*C*S := by ring
            _ = Γ*C*1*S := by ring
            _ ≤ _ := by gcongr
    · have hp : power β ≤ power α := power_mono (by linarith only [split_degree hs,degree_pos γ])
      have hAβ' : r * ‖jet β O x‖ ≤ C*T :=
        weaken hm (hmin.trans hJ) hp (norm_nonneg _) (hAβ.high (List.length_pos_of_ne_nil hβ))
      calc
        _ = (r * ‖jet β O x‖) * Γ * (σ*‖H‖) := by ring
        _ ≤ (C*T)*Γ*(σ*(ε*U)) := by gcongr
        _ = Γ*C*U*(σ*(ε*T)) := by ring
        _ = _ := by rw [hσT]
  have hsum := sum_splits hN (k := 0)
    (fun s => σ • term s) hm hC₀ hterm
  have hsmoothSum : σ • interior 0 α O bN x = ((splits 0 α).map (fun s => σ • term s)).sum := by
    let L := σ • ContinuousLinearMap.id ℝ Rows
    change L (interior 0 α O bN x) = _
    rw [interior, map_list_sum, List.map_map]
    rfl
  rw [← hsmoothSum,norm_smul,Real.norm_eq_abs,abs_of_nonneg hσ] at hsum
  have hUnits := ordinary_endpoint_clock_units q e t d₀ g x α ε he.ne' heq hq hz hg hgn hsl hr
  change out (interior 0 α (operator q.e ∘ z) b x) = outN (interior 0 α O bN x) at hUnits
  have hE : ‖E‖ ≤ G * (‖outN‖ * ‖interior 0 α O bN x‖) := by
    change ‖g x • out (interior 0 α (operator q.e ∘ z) b x)‖ ≤ _
    rw [hUnits,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hG (outN.le_opNorm _) (norm_nonneg _) hG₀
  change r * (σ * ‖E‖) ≤ G * ‖outN‖ * ((2:ℝ)^N * (Γ*C*U)) * S
  calc
    _ ≤ r * (σ * (G * (‖outN‖ * ‖interior 0 α O bN x‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hσ) hr₀
    _ = (G*‖outN‖) * (r * (σ*‖interior 0 α O bN x‖)) := by ring
    _ ≤ (G*‖outN‖) * ((2:ℝ)^N * (Γ*C*U*S)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hG₀ (norm_nonneg _))
    _ = _ := by ring

/-- The complete projected endpoint on the actual cut, including the
native combined residual and all ordered affine clock corrections.
Both terms enter the same lower pairing through the one outer lapse. -/
theorem entrance_ordinary_endpoint_paid (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hK : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ v ∈ K, (symbols e).RegularAt v) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε Γ G : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let ξ := gradient z x
    0 < m → m ≤ q.J p → q.J p ≤ 1 → 0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    0 < α.length → α.length ≤ N → zN x ∈ K →
    t dt = 1 → t db = 0 → (∀ i : Axis, t (dy i) = 0) →
    D dt g x = 0 → D db g x = 0 →
    PressureWord.Smooth q p → ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x → g x ≠ 0 →
    (∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    ‖gradientUnits ε (gradient (state q) p)‖ ≤ ε*U →
    ‖gradientUnits ε ξ‖ ≤ ε*U → |g x| ≤ G → 0 ≤ Γ →
    (∀ γ : Word, γ.length ≤ N → γ ≠ [] → ‖jet γ (endpointClockMap t g) x‖ ≤ Γ) →
    let out := ordinaryQ0CLM (Top.c q p)
    let outN := ordinaryQ0CLM ((symbols e).coeff (zN x))
    let E := out (g x • (jet α (forcing q.e ∘ z) x -
      jet α (entrancePressureOperator q t d₀ g) x ξ))
    m ^ power α * (Real.sqrt (q.J p) * ‖E‖) ≤
      G * ‖outN‖ * (C₁ + (2:ℝ)^N * (Γ*C₂*U)) * pulledScaledSize q F ε N m x := by
  obtain ⟨C₁,hC₁,hNative⟩ := ordinary_endpoint_native_paid e N U hK hU hrK
  obtain ⟨C₂,hC₂,hClock⟩ := ordinary_endpoint_clock_paid e N U hK hU hrK
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro q t d₀ g x α m ε Γ G F p z zN ξ hm hmin hJ he he₁ heq hα hN hx ht hb hy h0 hgb
    hq hz hg hn ha hr hLow hNativeGrad hCutGrad hG hΓ hJets out outN E
  let σ := Real.sqrt (q.J p)
  let r := m ^ power α
  let S := pulledScaledSize q F ε N m x
  let native := fun w => forcing q.e w - operator q.e w (gradient (state q) p)
  let b := fun y => endpointClockMap t g y ξ
  let En := g x • out (jet α (native ∘ z) x)
  let Ec := g x • out (interior 0 α (operator q.e ∘ z) b x)
  have h₁ := hNative q t d₀ g x α m ε G hm hmin hJ he he₁ heq hα hN hx hz hr hLow hNativeGrad hG
  have h₂ := hClock q t d₀ g x α m ε Γ G hm hmin hJ he he₁ heq hα hN hx hq hz hg hn ha hr
    hLow hCutGrad hG hΓ hJets
  change r * (σ * ‖En‖) ≤ G * ‖outN‖ * C₁ * S at h₁
  change r * (σ * ‖Ec‖) ≤ G * ‖outN‖ * ((2:ℝ)^N * (Γ*C₂*U)) * S at h₂
  have heqE : E = En - Ec := by
    have hE := entrance_endpoint_native q t d₀ g x α ht hb hy hg h0 hgb hn hq hz ha
    change jet α (forcing q.e ∘ z) x - jet α (entrancePressureOperator q t d₀ g) x ξ =
      jet α (native ∘ z) x - interior 0 α (operator q.e ∘ z) b x at hE
    change out (g x • (jet α (forcing q.e ∘ z) x -
      jet α (entrancePressureOperator q t d₀ g) x ξ)) = _
    rw [hE]
    simp only [map_smul, map_sub, smul_sub, En, Ec]
  change r * (σ*‖E‖) ≤ _
  rw [heqE]
  calc
    _ ≤ r * (σ*(‖En‖+‖Ec‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)
    _ = r * (σ*‖En‖) + r * (σ*‖Ec‖) := by ring
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Recovery.Product

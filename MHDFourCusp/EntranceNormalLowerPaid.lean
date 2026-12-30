import MHDFourCusp.EntranceNormalLowerSource
import MHDFourCusp.EntranceLowerClockProduct
import MHDFourCusp.TiltedInteriorStateTame

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open scoped ContDiff

theorem normalSourceRows_norm (r : Rows) : ‖normalSourceRows r‖ ≤ ‖r‖ := by
  change ‖(r.2.1.1,r.2.1.2.1)‖ ≤ ‖r‖
  rw [Prod.norm_def]
  exact max_le ((norm_fst_le r.2.1).trans ((norm_fst_le r.2).trans (norm_snd_le r)))
    ((norm_fst_le r.2.1.2).trans ((norm_snd_le r.2.1).trans ((norm_fst_le r.2).trans (norm_snd_le r))))

theorem normalSourceRows_terms (A : Point → Grad Q →L[ℝ] Rows)
    (Y : Point → Grad Q) (x : Point) (β : Word)
    (hs : ContDiffAt ℝ ∞ A x) :
    terms 1 β (fun y => normalSourceRows.comp (A y)) Y x =
      normalSourceRows (terms 1 β A Y x) := by
  let L := (ContinuousLinearMap.compL ℝ (Grad Q) Rows H) normalSourceRows
  unfold terms
  rw [map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  change jet s.1 (fun y => L (A y)) x (jet s.2 Y x) = _
  rw [jet_linear hs L s.1]
  rfl

/-- The actual two source rows of the lower word are strong enough
for the normal-slot replacement. No high derivative of the prescribed
clock is required to be small in the solution's energy. -/
theorem entrance_normal_lower_paid
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hK : IsCompact K) (hU : 1 ≤ U) (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
        (x : Point) (α β : Word) (m ε Γ : ℝ),
      let F := affineClock t d₀ g
      let p := F x
      let z := state q ∘ F
      let zN := LowerMatrix.normalized ε ∘ z
      let a := fun y (j : Axis) => t y * D (dy j) g y
      0 < m → m ≤ q.J p → q.J p ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      zN x ∈ K → α.length = N → 1 ≤ power α →
      0 < β.length → β.length < α.length → β.count none ≤ α.count none →
      t dt = 1 → t db = 0 → (∀ j : Axis, t (dy j) = 0) →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 ∧
        D db g y = 0 ∧ g y ≠ 0) →
      (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
      DifferentiableAt ℝ (nativeAffineWord t d₀ g β (state q)) p →
      ContDiffAt ℝ ∞ g x → (∀ j, ContDiffAt ℝ ∞ (fun y => a y j) x) →
      (∀ᶠ y in 𝓝 x, q.Valid (F y)) → ContDiffAt ℝ ∞ z x →
      (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
      (∀ γ : Word, γ.length ≤ N → 2*γ.length ≤ N+1 →
        m ^ low γ * ‖jet γ zN x‖ ≤ U) → 0 ≤ Γ →
      (∀ (ν : ClockBranch) (γ : Word), γ.length ≤ N →
        ‖jet γ (clockScalar (F := Grad Q →L[ℝ] Rows)
          (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) →
      let X := PressureEnergy.Graph.diff (Top.entranceWordColumn q t d₀ g β) p
      let E := StripNorm.rowError (Top.c q p) X
      m ^ (power α+3/10) * ‖(E.v,E.compat)‖ ≤
        (C₀+Γ*C₁) * pulledScaledSize q F ε N m x := by
  have hU₀ := zero_le_one.trans hU
  obtain ⟨CF,hCF,hCompF⟩ := composition N N hK hU₀
    (f := fun y => normalSourceRows (forcing e y))
    (fun y hy => normalSourceRows.contDiff.contDiffAt.comp y (forcing_smooth (hrK y hy)))
  obtain ⟨CP,hCP,hCompP⟩ := composition N N hK hU₀
    (fun y hy => op_smooth (hrK y hy))
  let P₀ := ∑ ν : ClockBranch, ‖clockMaskCLM ν‖
  let C₁ := 4 * ((2:ℝ)^N * ((2:ℝ)^N * ((CP*P₀)*U)))
  have hP₀ : 0 ≤ P₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨CF,C₁,hCF,by dsimp [C₁]; positivity,?_⟩
  intro q t d₀ g x α β m ε Γ F p z zN a hm hmJ hJ he he₁ heq hznK hN hp
    hβ hβα hβt ht hb hy hg hi hL hgv ha hv hz hr hLow hΓ hClock X E
  let J := q.J p
  let S := pulledScaledSize q F ε N m x
  let T := S/(ε*Real.sqrt J)
  let r := m^(power α-3/5)
  let Θ : Point → InterceptParam := fun y => (zN y,g y,a y)
  let Y := fun y => ε • zN y
  let W := inputUnits ε ∘ z
  let P := tiltedCoeff e ∘ Θ
  have hJp : 0 < J := hm.trans_le hmJ
  have hm₁ := hmJ.trans hJ
  have hT : 0 ≤ T := div_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg he.le (Real.sqrt_nonneg _))
  have hzn := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hzt := normalized_state_tame q F x N m ε U hm hmJ hJ he he₁ hU hz hLow
  have hAt : Tame N m T CP (operator e ∘ zN) x :=
    fun γ hγ => hCompP hm hm₁ hT hzn hznK hzt γ hγ hγ
  have hYt := tame_const_scale zN x N m T U ε hm he.le hzn hzt
  have hY : W = Y := by
    funext y
    change inputUnits ε (z y) = ε • LowerMatrix.normalized ε (z y)
    rw [normalized_inputUnits ε he.ne',ContinuousLinearMap.smul_apply,smul_smul,
      mul_inv_cancel₀ he.ne',one_smul]
  obtain ⟨_,_,_,hgn⟩ := hg.self_of_nhds
  have hΘ : ContDiffAt ℝ ∞ Θ x := hzn.prodMk (hgv.prodMk (contDiffAt_pi.mpr ha))
  have hP : ContDiffAt ℝ ∞ P x :=
    (tiltedCoeff_smooth e (Θ x) hr.self_of_nhds hgn).comp x hΘ
  have hOp : r * ‖terms 1 β P (gradient Y) x‖ ≤ Γ*C₁*(ε*T) := by
    have hh := tilted_lower_clock_bound e zN g a Y x α β N m T (ε*U) CP P₀ Γ
      hm hm₁ hT (mul_nonneg he.le hU₀) hCP hP₀ hΓ hN.le hp hβα hβt
      hgv hgn ha ((op_smooth (hrK _ hznK)).comp x hzn) (hzn.const_smul ε)
      hAt hYt (fun ν => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ ν)) hClock
    exact hh.trans_eq (by dsimp [C₁]; ring)
  let Q := fun y => normalSourceRows (forcing e (zN y))
  have hβN : β.length ≤ N := by omega
  have hQ := (hCompF hm hm₁ hT hzn hznK hzt β hβN hβN).high hβ
  have hQ' : r * ‖jet β Q x‖ ≤ CF*T :=
    weaken hm hm₁ (short_le hp hβα (by omega)) (norm_nonneg _) hQ
  have hEq := entrance_normal_lower_source_exact q e t d₀ g x β ε he.ne' heq ht hb hy hg hi hL hgv ha hv hz hr
  change (E.v,E.compat) = (ε*ε) • jet β Q x -
      terms 1 β (fun y => normalSourceRows.comp (P y)) (gradient W) x at hEq
  rw [hY,normalSourceRows_terms _ _ _ _ hP] at hEq
  have hr0 : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hq' : r * ‖(ε*ε) • jet β Q x‖ ≤ CF*(ε*T) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he.le he.le)]
    calc
      _ = (ε*ε) * (r*‖jet β Q x‖) := by ring
      _ ≤ (ε*ε) * (CF*T) := mul_le_mul_of_nonneg_left hQ' (mul_nonneg he.le he.le)
      _ ≤ ε * (CF*T) := mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left he₁ he.le) (mul_nonneg hCF hT)
      _ = _ := by ring
  have hsrc : r * ‖(E.v,E.compat)‖ ≤ (CF+Γ*C₁)*(ε*T) := by
    rw [hEq]
    calc
      _ ≤ r * (‖(ε*ε) • jet β Q x‖ + ‖normalSourceRows (terms 1 β P (gradient Y) x)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr0
      _ ≤ _ := by
        rw [mul_add,add_mul]
        exact add_le_add hq' ((mul_le_mul_of_nonneg_left (normalSourceRows_norm _) hr0).trans hOp)
  have hpow : m^(power α+3/10) = m^(9/10 : ℝ)*r := by
    rw [← Real.rpow_add hm]; congr 1; ring
  have hSqrt : m^(9/10 : ℝ) ≤ Real.sqrt J := by
    refine (Real.rpow_le_rpow_of_exponent_ge hm hm₁ (show (1/2:ℝ) ≤ 9/10 by norm_num)).trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hmJ
  have hJT : Real.sqrt J*(ε*T) = S := by
    have hh := Real.sqrt_ne_zero'.mpr hJp
    dsimp [T]; field_simp [he.ne',hh] <;> ring
  rw [hpow,mul_assoc]
  calc
    _ ≤ Real.sqrt J * ((CF+Γ*C₁)*(ε*T)) :=
      mul_le_mul hSqrt hsrc (by positivity) (Real.sqrt_nonneg _)
    _ = (CF+Γ*C₁)*(Real.sqrt J*(ε*T)) := by ring
    _ = _ := by rw [hJT]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_normal_lower_paid

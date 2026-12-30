import MHDFourCusp.EntranceEndpointLinear
import MHDFourCusp.EntranceInteriorRoughGeometry
import MHDFourCusp.EntranceTimeInterceptAmplitude
import MHDFourCusp.SmallFrozen
import MHDFourCusp.RecoveryFrozenFineBound

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

def nativeEndpointTestCost (M : ℝ) := M*(1+2*M)+2*M

theorem native_endpoint_test_cost (c : SmallFrozen.Coeff) {δ M : ℝ}
    (h : Equivalence.Bounds c δ M) :
    ‖frozenFineCLM c‖ ≤ nativeEndpointTestCost M := by
  have hM := zero_le_one.trans h.one
  refine ContinuousLinearMap.opNorm_le_bound _
    (by unfold nativeEndpointTestCost; positivity) fun w => ?_
  let r : Rows := (0,w,0)
  have hw := Recovery.fine_image_cost c w h
  change ‖frozenFineCLM c (fine r)‖ ≤ _
  rw [frozenFineCLM_apply c r]
  have hCost : Recovery.fineImageCost (Fin 2) M = nativeEndpointTestCost M := by
    simp [nativeEndpointTestCost, Recovery.fineImageCost]
  rw [← hCost]
  exact hw

/-- The native state part of the endpoint has a physical ε after
the frozen fine test. The compact set supplies only a bounded
normalized operator; the amplitude smallness is required only of
the low jet of the actual chart. -/
theorem entrance_endpoint_native_state_paid
    (e : Eigen) (D₀ : ℝ) {K₀ : Set Q}
    (hK₀ : IsCompact K₀) (hD₀ : 1 ≤ D₀)
    (hReg : ∀ z ∈ K₀, (symbols e).RegularAt z) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
        (x : Point) (α : Word) (ε G A₁ M L : ℝ) {K : Set Q},
      let F := affineClock t d₀ g
      let p := F x
      let z := state q p
      let zN := LowerMatrix.normalized ε z
      q.J p ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε →
      z ∈ K₀ → SmallCoefficient.Low q p ε D₀ →
      StripNorm.UniformTest (symbols e) Top.form K M L → zN ∈ K →
      t dt = 1 →
      (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
      (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
      ContDiffAt ℝ ∞ (state q ∘ F) x →
      |g x| ≤ G → 0 ≤ A₁ →
      (∀ a b, |A q p a b| ≤ A₁ * (‖a‖ * ‖b‖)) →
      let H₀ := entranceWordColumn q t d₀ g α p
      let W := pulledStateJet q F α x
      let V := ((c q p).Z H₀, Corrected.B (c q p) H₀)
      let E := g x • frozenFineTest (c q p)
        (leading q.e z (gradient (state q) p) (Frame.H (Fin 2) State W))
      let E0 := A q p V.1 V.1 + ∑ j, A q p (V.2 j) (V.2 j)
      let CE := (2*M+1) * ((2*M+1) * M * (2*M+1))
      |2*A q p V.1 E.1 + ∑ j, 2*A q p (V.2 j) (E.2 j)| ≤
        (3*A₁ * (G * ε * nativeEndpointTestCost M * C) *
          ((1+CE)*L)) * E0 := by
  have hd : 0 ≤ D₀ := zero_le_one.trans hD₀
  have hR : ∀ z ∈ SmallFrozen.envelope K₀ D₀, (symbols e).RegularAt z :=
    fun _ hz => SmallFrozen.regular_envelope hReg hz
  obtain ⟨P,hP⟩ := StripNorm.Frozen.bounded_exists (SmallFrozen.compact_envelope hK₀ D₀) hR
    none normalIndex sideIndex hd
  let C := max 1 P
  refine ⟨C,zero_le_one.trans (le_max_left _ _),?_⟩
  intro q t d₀ g x α ε G A₁ M L K F p z zN hJ hε hε₁ heq hz hLow
    hTest hzN ht hv hi hq hG hA₁ hform H₀ W V E E0 CE
  let J := q.J p
  let ξ := gradient (state q) p
  let a := Frame.H (Fin 2) State W
  let cN := (symbols e).coeff zN
  let R := StripNorm.Frozen.linear (symbols e) none normalIndex sideIndex
      (zN, SmallFrozen.normalizedGrad ε ξ)
  let Fcost := G * ε * nativeEndpointTestCost M * C
  have hvalid : q.Valid p := hv.self_of_nhds
  have hJp : 0 < cN.J := hvalid.positive
  obtain ⟨δ,hδ,hbounds⟩ := hTest.estimates
  obtain ⟨hb,hLower⟩ := hbounds _ hzN hJp.le hJ
  have hmap := native_endpoint_test_cost cN hb
  have hcost₀ : 0 ≤ nativeEndpointTestCost M := (norm_nonneg _).trans hmap
  have hG0 := (abs_nonneg _).trans hG
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hFcost : 0 ≤ Fcost := by dsimp [Fcost]; positivity
  have hzK : zN ∈ SmallFrozen.envelope K₀ D₀ := SmallFrozen.normalized_mem hz hε hε₁ hLow
  have hr : (symbols e).RegularAt zN := hR _ hzK
  have hRnorm : ‖R‖ ≤ C :=
    (hP (zN,SmallFrozen.normalizedGrad ε ξ) hzK
      (SmallFrozen.normalized_grad_bound hε hd hLow)).trans (le_max_right 1 P)
  have hEq : SmallFrozen.scaleQ ε zN = z := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε z) = z
    rcases z with ⟨u,v,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,hε.ne']
  have hc : c q p = SmallFrozen.scaleCoeff ε cN := by
    have hh := SmallFrozen.coeff_scale hε.ne' hr
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε zN) = _ at hh
    rw [hEq,← heq] at hh
    exact hh
  have hFine : fine (leading q.e z ξ a) = scaleBlock ε 1 (R a) := by
    have hPhys : (symbols q.e).RegularAt z := by
      rw [heq,← hEq]
      exact SmallFrozen.regular_scale hr ε
    rw [leading_frozen hPhys]
    have hh := SmallFrozen.normalized_linear (z := z) (e := e) hε.ne' hr ξ a
    rw [← heq] at hh
    change _ = (ε • (R a).1,ε • (R a).2.1,(R a).2.2) at hh
    rw [hh]
    simp [scaleBlock]
  have hE : E = (g x) • (ε • frozenFineCLM cN (R a)) := by
    change g x • frozenFineCLM (c q p) (fine (leading q.e z ξ a)) = _
    rw [hc,hFine,intercept_test_scale]
  have hnorm : ‖E‖ ≤ Fcost * ‖a‖ := by
    rw [hE,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hε]
    have hRa := (R.le_opNorm a).trans (mul_le_mul_of_nonneg_right hRnorm (norm_nonneg _))
    have hn := ((frozenFineCLM cN).le_opNorm (R a)).trans
      (mul_le_mul hmap hRa (norm_nonneg _) hcost₀)
    calc
      _ ≤ G * (ε * (nativeEndpointTestCost M * (C * ‖a‖))) :=
        mul_le_mul hG (mul_le_mul_of_nonneg_left hn hε.le) (by positivity) hG0
      _ = _ := by dsimp [Fcost]; ring
  have hcol : H₀ = StripNorm.column W := entranceWordColumn_at q t d₀ g α x ht hi
  have pull_zero (P : Q →L[ℝ] State)
      (h : ∀ᶠ y in 𝓝 x, q.e.ℓ (P (state q (F y))) = 0) : q.e.ℓ (P W) = 0 :=
    (jet_linear hq (q.e.ℓ.comp P) α).symm.trans
      ((jet_congr (g := fun _ => (0:ℝ)) h α).self_of_nhds.trans (jet_zero α))
  have zeroN (w : State) (h : q.e.ℓ w = 0) : cN.ℓ w = 0 := by
    change (c q p).ℓ w = 0 at h
    rw [hc] at h
    change (ε⁻¹ * cN.ℓ w) = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hε.ne')
  have hV0 : cN.ℓ cN.V = 0 := by
    have hv0 := hvalid.base.residual
    change (c q p).ℓ (c q p).V = 0 at hv0
    rw [hc] at hv0
    simpa only [SmallFrozen.scaleCoeff,ContinuousLinearMap.smul_apply,map_smul,
      smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hε.ne',one_mul] using hv0
  have hR0 : cN.ℓ cN.R = 1 := by
    have hv0 := hvalid.base.normalized
    change (c q p).ℓ (c q p).R = 1 at hv0
    rw [hc] at hv0
    simpa only [SmallFrozen.scaleCoeff,ContinuousLinearMap.smul_apply,map_smul,
      smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hε.ne',one_mul] using hv0
  let u := StripNorm.column (SmallDensity.scaled ε W)
  have huV : cN.ℓ u.v = 0 := zeroN _ (pull_zero residual (hv.mono fun _ hy => hy.base.residual))
  have huW (i : Axis) : cN.ℓ (u.w i) = 0 := by
    have hy : PressureRows.label (dy i) = 0 := by
      change Cartesian.e (some i.succ) (some 0) = 0
      simp [Cartesian.e]
    exact zeroN _ (pull_zero (transverseState i)
      (hv.mono fun _ ha => (ha.gauge (dy i)).self_of_nhds.trans hy))
  have hZ : V.1 = cN.Z u := by
    change (c q p).Z H₀ = _
    rw [hcol,hc,SmallDensity.Z_eq]
  have hB : V.2 = Corrected.B cN u := by
    change Corrected.B (c q p) H₀ = _
    rw [hcol,hc,SmallDensity.B_eq]
  have hNormA (w : State) : ‖w‖^2 ≤ L * A q p w w := (hTest.form _ hzN w).reverse
  have hpair : 2*(‖V‖*‖a‖) ≤ (1+CE)*L*E0 := by
    have hp := Recovery.endpoint_same_column_pair cN u (A q p) hb hδ hLower hJp hR0 hV0 huV huW hNormA
    change 2*(‖(cN.Z u,Corrected.B cN u)‖*‖a‖) ≤
      (1+CE)*L*Coupling.square (A q p) (cN.Z u) (Corrected.B cN u) at hp
    rw [← hZ,← hB] at hp
    exact hp
  calc
    _ ≤ 6*A₁*(‖V‖*‖E‖) := fine_pair_abs_le (A q p) V E A₁ hA₁ hform
    _ ≤ 6*A₁*(‖V‖*(Fcost*‖a‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)) (by positivity)
    _ = (3*A₁*Fcost)*(2*(‖V‖*‖a‖)) := by ring
    _ ≤ (3*A₁*Fcost)*((1+CE)*L*E0) := mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_endpoint_native_state_paid

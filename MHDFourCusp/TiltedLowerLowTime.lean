import MHDFourCusp.TiltedLowerStateCoefficient
import MHDFourCusp.TiltedLowerSignedMixed

/-!
# A normal square estimate for the time singleton at every lower order

For power less than one the time-to-side replacement can lose its gain
at the cutoff. Even above the cutoff, the number of time letters can
exceed the weight. Keep the explicit spacing hit as a normal image
at every order. Recover its input in the lower unweighted mass, then give
one eighth of the normal square to this term. The two derivatives at
fixed spacing are exactly those in the higher weight calculation.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open Recovery.Product
open PressureRows (Chart Eigen Axis D dy clockChange HasD)
open Divergence (dt)
open scoped ContDiff

/-- There are at most sixteen time letters below the cutoff. -/
theorem lower_small_power_time_count (α : Word) (hp : power α < 1) :
    α.count none ≤ 16 := by
  have h : (α.count none : ℝ) ≤ α.length := by
    exact_mod_cast (List.count_le_length (a := none) (l := α))
  have hw := degree_weight α
  unfold degree Weights.degree at hw
  have h17 : (α.count none : ℝ) < 17 := by linarith only [hw,h,hp]
  have hn : α.count none < 17 := by exact_mod_cast h17
  omega

/-- The derivative of the pulled spacing carries exactly one lapse.
The multiplier derivative in the normal direction is not used here. -/
theorem lower_time_rate_of_count (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) {P ε : ℝ}
    {n : ℕ} (hn : α.count none ≤ n) (ht : t dt = 1) (hg : DifferentiableAt ℝ g x)
    (h0 : D dt g x = 0) (hpos : 0 < g x)
    (hv : q.Valid (affineClock t d₀ g x))
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P) :
    |-(α.count none : ℝ) * D dt (q.J ∘ affineClock t d₀ g) x| ≤
      g x * ε * ((n:ℝ)*P) := by
  let F := affineClock t d₀ g
  have hF : HasD x dt F (g x • dt) := by
    simpa only [F,affineClock,add_zero] using
      (PressureRows.clockChange_time t dt g x hg ht h0).add (HasD.const x dt d₀)
  have hcomp := (HasD.eval (hv.J_D dt).diff (g x • dt)).comp
    (z := x) (a := dt) (f := F) hF
  have hJ : D dt (q.J ∘ F) x = g x * D dt q.J (F x) := by
    simpa only [D,map_smul,smul_eq_mul] using hcomp.value
  have htJ : Top.dJ q (F x) .t = D dt q.J (F x) :=
    PressureEnergy.partial_eq (hv.J_D dt).diff .t
  have hsmall : |Top.dJ q (F x) .t| ≤ P*ε := h.dJ .t (by nofun)
  rw [htJ] at hsmall
  change |-(α.count none : ℝ) * D dt (q.J ∘ F) x| ≤ _
  rw [hJ,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,abs_of_pos hpos]
  have hcount : (α.count none : ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_le_mul hcount
    (mul_le_mul_of_nonneg_left hsmall hpos.le) (by positivity) (Nat.cast_nonneg _)).trans_eq (by ring)

/-- This coefficient is used only in the final frozen test. The slope
operator itself always uses the original physical eigenstructure. -/
def omitFinalM (b : SmallFrozen.Coeff) : SmallFrozen.Coeff :=
  {b with M := ContinuousLinearMap.id ℝ State}

/-- The explicit hit has no lapse in its input. Evaluate the slope at
unit lapse so that the normalized operator remains regular. -/
def lowerTimeInput (e : Eigen) (z : Q) (a : Axis → ℝ) (w : Q) : State :=
  (frozenFineCLM (omitFinalM ((symbols e).coeff z)) (slopeOp e (z,1,a) w)).1

theorem lower_time_preimage (q : Chart) (p : Point) (a : Axis → ℝ) (w : Q)
    {e : Eigen} {ε : ℝ} (he : 0 < ε) (heq : q.e = e.scaled ε)
    (hr : (symbols e).RegularAt (LowerMatrix.normalized ε (state q p))) :
    let z := LowerMatrix.normalized ε (state q p)
    let b := c q p
    let R := assemble (explicitJTimeRows b (clockInput a (StripNorm.column w)))
    lowerNonJFineMap b R = b.M (lowerTimeInput e z a (inputUnits ε w)) := by
  intro z b R
  let b₁ := (symbols e).coeff z
  have hunit : SmallFrozen.scaleQ ε z = state q p := by
    unfold z
    rcases state q p with ⟨s,k,r⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hb : b = SmallFrozen.scaleCoeff ε b₁ := by
    have h := SmallFrozen.coeff_scale he.ne' hr
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε z) = _ at h
    rw [hunit,← heq] at h
    exact h
  have hb' : SmallFrozen.scaleCoeff ε (omitFinalM b₁) = omitFinalM b := by
    rw [hb]
    rfl
  have hc := congrArg Prod.fst (slope_test_covariance e (omitFinalM b₁)
    (z,1,a) ε he.ne' hr w)
  rw [hb',slopeOp_value] at hc
  change (frozenFineCLM (omitFinalM b)
    (fine (actualTimeRowsSlope (e.scaled ε) (SmallFrozen.scaleQ ε z) 1 a w))).1 =
    lowerTimeInput e z a (inputUnits ε w) at hc
  rw [hunit,← heq,actualTimeRowsSlope,inv_one,one_smul] at hc
  have hpre : lowerNonJFineMap (omitFinalM b) R =
      lowerTimeInput e z a (inputUnits ε w) := hc
  rw [← hpre,lowerNonJFineMap_apply,lowerNonJFineMap_apply]
  rfl

theorem omitFinalM_norm (b : SmallFrozen.Coeff) (P : ℝ)
    (hP : 0 ≤ P) (hC : ∀ i, ‖b.C i‖ ≤ P) (v : Block) :
    ‖(frozenFineCLM (omitFinalM b) v).1‖ ≤ (1+2*P)*‖v‖ := by
  have he : (frozenFineCLM (omitFinalM b) v).1 = v.1 + ∑ i, b.C i (v.2.1 i) := by
    simp [frozenFineCLM,omitFinalM,Column.Coeff.C]
  have h (i : Axis) : ‖b.C i (v.2.1 i)‖ ≤ P*‖v‖ :=
    ((b.C i).le_opNorm _).trans (mul_le_mul (hC i)
      ((norm_le_pi_norm v.2.1 i).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
      (norm_nonneg _) hP)
  rw [he,Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add (norm_fst_le v)
    ((norm_add_le _ _).trans (add_le_add (h 0) (h 1)))).trans_eq (by ring))

/-- The operator in the absorption threshold is uniformly bounded on
the fixed normalized chart, including every admissible clock slope. -/
theorem lower_unit_slope_uniform (e : Eigen) {K : Set Q} (hK : IsCompact K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ a : Axis → ℝ, (∑ i, |a i|) ≤ 1/4 →
      ‖slopeOp e (z,1,a)‖ ≤ B := by
  let A := Metric.closedBall (0 : Axis → ℝ) (1/4 : ℝ)
  let ψ : Q × (Axis → ℝ) → InterceptParam := fun v => (v.1,1,v.2)
  have hψ : Continuous ψ := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hc : IsCompact (K ×ˢ A) := hK.prod (isCompact_closedBall _ _)
  have h : ContinuousOn (fun v => ‖slopeOp e (ψ v)‖) (K ×ˢ A) := by
    intro v hv
    have hs := slopeOp_smooth e (ψ v) (hr v.1 hv.1) (one_ne_zero)
    exact (hs.continuousAt.comp hψ.continuousAt).norm.continuousWithinAt
  obtain ⟨b,hb⟩ := (hc.image_of_continuousOn h).bddAbove
  refine ⟨max 0 b, le_max_left _ _, ?_⟩
  intro z hz a ha
  have ha' : a ∈ A := by
    rw [show A = Metric.closedBall (0 : Axis → ℝ) (1/4 : ℝ) from rfl,
      Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    intro i
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans ha
  exact (hb ⟨(z,a),⟨hz,ha'⟩,rfl⟩).trans (le_max_right _ _)

def lowerLowClockCost (n : ℕ) (P B M H : ℝ) : ℝ := ((n:ℝ)*P) * ((1+2*P)*B) * lowerWordCost M H

/-- The whole input, before applying the final normal matrix. This
estimate uses the normalized commuted word once. No transverse
derivative and no factor of inverse spacing occur. -/
theorem lower_time_input_budget
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) {e : Eigen} {ε P B M H u T S : ℝ}
    (he : 0 < ε) (heq : q.e = e.scaled ε)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    {n : ℕ} (hn : α.count none ≤ n) (ht : t dt = 1) (hg : DifferentiableAt ℝ g x)
    (h0 : D dt g x = 0) (hpos : 0 < g x)
    (hv : q.Valid (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hu : 0 ≤ u) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := lowerClockSlope t g x
    let w := jet α z x
    let rate := -(α.count none : ℝ) * D dt (q.J ∘ F) x
    (symbols e).RegularAt (zN x) →
    ‖slopeOp e (zN x,1,a)‖ ≤ B →
    u * (ε * ‖jet α zN x‖) ≤ lowerWordCost M H * (u*Real.sqrt T + S) →
    u * ‖rate • lowerTimeInput e (zN x) a (inputUnits ε w)‖ ≤
      g x * ε * lowerLowClockCost n P B M H * (u*Real.sqrt T + S) := by
  intro F z zN a w rate hr hB hw
  let p := F x
  let b := (symbols e).coeff (zN x)
  let v := inputUnits ε w
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hB
  have hC (i : Axis) : ‖b.C i‖ ≤ P := by
    have hunit : SmallFrozen.scaleQ ε (zN x) = z x := by
      change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
      rcases z x with ⟨s,k,r⟩
      simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
    have hb : c q p = SmallFrozen.scaleCoeff ε b := by
      have hscale := SmallFrozen.coeff_scale he.ne' hr
      change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = _ at hscale
      rw [hunit,← heq] at hscale
      exact hscale
    have hi : ‖(c q p).C i‖ ≤ P := h.C i
    rw [hb] at hi
    exact hi
  have hvnorm : ‖v‖ = ε * ‖jet α zN x‖ := by
    have hunit : (LowerMatrix.normalized ε ∘ z) = fun y => (ε⁻¹ • inputUnits ε) (z y) :=
      funext fun y => normalized_inputUnits ε he.ne' (z y)
    have hv' : ε • jet α zN x = v := by
      change ε • jet α (LowerMatrix.normalized ε ∘ z) x = _
      rw [hunit,jet_linear hz (ε⁻¹ • inputUnits ε),ContinuousLinearMap.smul_apply,
        smul_inv_smul₀ he.ne']
    rw [← hv',norm_smul,Real.norm_eq_abs,abs_of_pos he]
  have hin : ‖lowerTimeInput e (zN x) a v‖ ≤ (1+2*P)*B*‖v‖ := by
    have hs := ((slopeOp e (zN x,1,a)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    rw [mul_assoc]
    exact (omitFinalM_norm b P hP hC _).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hrate : |rate| ≤ g x * ε * ((n:ℝ)*P) :=
    lower_time_rate_of_count q t d₀ g x α hn ht hg h0 hpos hv h
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ u * (g x * ε * ((n:ℝ)*P) * ((1+2*P)*B*‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hrate hin (norm_nonneg _) (by positivity)) hu
    _ = g x * ε * ((n:ℝ)*P) * ((1+2*P)*B) * (u * (ε * ‖jet α zN x‖)) := by
      rw [hvnorm]
      ring
    _ ≤ g x * ε * ((n:ℝ)*P) * ((1+2*P)*B) * (lowerWordCost M H * (u*Real.sqrt T + S)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by unfold lowerLowClockCost; ring

/-- At every power the time term costs one eighth of the signed
normal square, a prescribed fraction of the unweighted lower mass,
and the same two held-time errors. All three terms are evaluated at
the actual solution. This estimate requires a positive multiplier
derivative and the displayed quantitative absorption condition. Take
n equal to the word length, the time count, or a common upper bound.
For power below one, the uniform choice n = 16 follows from
`lower_small_power_time_count`. -/
theorem entrance_lower_nonJ_time_eighth
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (cut : ℝ → ℝ) (ν : ℝ) (N n : ℕ) (e : Eigen) (K : Set Q)
    (m ε P B M H G₀ K₀ Kₛ Bθ η : ℝ)
    (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hα : 0 < α.length) (hn : α.count none ≤ n) (hN : α.length ≤ N)
    (ht : t dt = 1) (h0 : D dt g x = 0)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hJ : let p := affineClock t d₀ g x; m ≤ q.J p ∧ q.J p ≤ 1)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M H)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hP : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hgpos : 0 < g x) (hG : |g x| ≤ G₀) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := lowerClockSlope t g
    let θ : Point → InterceptParam := fun y => (zN y,g y,a y)
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let W := entranceWordColumn q t d₀ g α
    let Z := G.Z W p
    let V := f.M p Z
    let L := Ring.inverse (f.lowerClockMatrix p (a x))
    let N₀ := f.lowerClockMatrix p (a x) - f.m p • f.M p
    let u := m ^ power α
    let T := lowerTiltedMass G W p (a x)
    let U := (8/3 : ℝ) * Real.sqrt ‖f.A p‖ *
      (u * Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x))
    let S := pulledScaledSize q F ε N m x
    ‖slopeOp e (zN x,1,a x)‖ ≤ B →
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K₀ →
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ Kₛ →
    ‖step none θ x‖ ≤ Bθ →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a x i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    0 < f.m' p →
    96*‖f.A p‖*ε*(lowerLowClockCost n P B M H)^2 ≤ η*f.m' p →
    u^2 * |2 * f.A p (N₀ Z) (L (lowerTimeSingleton q t d₀ g x α))| ≤
      (g x*f.m' p/8) * (u^2 * f.A p V (L V)) + g x*(η*ε)*(u^2*T + S^2) +
        lowerHeldCost e (θ x) α m G₀ K₀ Kₛ Bθ U S := by
  intro F p z zN a θ G f W Z V L N₀ u T U S hB hK₀ hKₛ hBθ hs htilt hd hmult hpos hsmall
  let w := pulledStateJet q F α x
  let rate := -(α.count none : ℝ) * D dt (q.J ∘ F) x
  let E := rate • lowerTimeInput e (zN x) (a x) (inputUnits ε w)
  let rs := step none (fun y => actualTimeRowsSlope q.e (z y) (g y) (a y) w) x
  let r₀ := step none (fun y => actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w) x
  let out := lowerNonJFineMap (c q p)
  let es := out (g x • (-(α.count none : ℝ) • rs))
  let e₀ := out (g x • (-(α.count none : ℝ) • r₀))
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hrec := entrance_lower_word_recovery q t d₀ g cut ν x α N m hm he he₁ heq hTest hK
    hα hN ht hJ.2 hv hInv hz hs htilt hd hmult
  have hE : u * ‖E‖ ≤ g x * ε * lowerLowClockCost n P B M H * (u*Real.sqrt T + S) :=
    lower_time_input_budget q t d₀ g x α he heq hP hn ht (hg.differentiableAt (by simp))
      h0 hgpos h.valid hz hu hr.self_of_nhds hB hrec.2.2
  have hpay := f.lower_nonJ_eighth p (a x) h.valid.ambient hs htilt hmult Z E
    hu hgpos hpos he.le hrec.1 hsmall hE
  have hheld := entrance_nonJ_held_time_source_norms q e t d₀ g x α N m ε G₀ K₀ Kₛ Bθ
    hm hJ.1 hJ.2 he he₁ hN hα heq h hz hg hgpos.ne' ha hr hG hK₀ hKₛ hBθ
  have hsum := hheld.2.2
  change out ((-(α.count none : ℝ) * g x) • (q.J p • rs + r₀)) = q.J p • es + e₀ at hsum
  have hrem := lower_nonJ_held_time_work G W t d₀ g x es e₀ m (power α) _ _ hm
    h.valid.ambient hs htilt hd hmult hJ.1 hheld.2.1 hheld.1
  have hrows := entrance_all_time_rows_signed q t d₀ g x α ht hInv h hz hg ha
  change g x • (-(α.count none : ℝ) •
    step none (entrancePressureOperator q t d₀ g) x (Pi.single none w)) =
      rate • assemble (explicitJTimeRows (c q p) (clockInput (a x) (W p))) +
      (-(α.count none : ℝ) * g x) • (q.J p • rs + r₀) at hrows
  have hcol : W p = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hInv
  have hpre : out (assemble (explicitJTimeRows (c q p) (clockInput (a x) (StripNorm.column w)))) =
      f.M p (lowerTimeInput e (zN x) (a x) (inputUnits ε w)) :=
    lower_time_preimage q p (a x) w he heq hr.self_of_nhds
  have hsplit : lowerTimeSingleton q t d₀ g x α = f.M p E + (f.J p • es + e₀) := by
    change out (g x • (-(α.count none : ℝ) •
      step none (entrancePressureOperator q t d₀ g) x (Pi.single none w))) =
        f.M p (rate • lowerTimeInput e (zN x) (a x) (inputUnits ε w)) + (q.J p • es + e₀)
    rw [hrows,map_add,hsum,hcol,map_smul,hpre,map_smul]
  rw [hsplit,map_add,map_add,mul_add]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg u)).trans ?_
  rw [mul_add]
  exact add_le_add hpay hrem


/-- The exterior estimate differentiates the whole time column at fixed
input. The coefficient norm is taken on the normalized chart, before the
physical test is restored. This identity also works in a spatial
coefficient direction. -/
theorem lower_time_column_derivative
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (i : Index) (w : Q) {ε : ℝ}
    (he : 0 < ε) (heq : q.e = e.scaled ε)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ k : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy k) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let θ : Point → InterceptParam :=
      fun y => (LowerMatrix.normalized ε (z y),g y,lowerClockSlope t g y)
    let b := (symbols e).coeff (θ x).1
    let T := fderiv ℝ (timeColumnOp e) (θ x) (step i θ x)
    lowerNonJFineMap (c q (F x)) (step i (entrancePressureOperator q t d₀ g) x
      (Pi.single none w)) = (frozenFineCLM b (T (inputUnits ε w))).1 := by
  intro F z θ b T
  let P := entrancePressureOperator q t d₀ g
  let ξ : Grad Q := Pi.single none w
  let A := (lowerNonJFineMap (c q (F x))).comp (ContinuousLinearMap.apply ℝ Rows ξ)
  let B := ((ContinuousLinearMap.fst ℝ State PressureRows.Bundle).comp
    (frozenFineCLM b)).comp (ContinuousLinearMap.apply ℝ Block (inputUnits ε w))
  have hθ : ContDiffAt ℝ ∞ θ x :=
    ((LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz).prodMk
      (hg.prodMk (contDiffAt_pi.mpr ha))
  have hunit (y : Point) : SmallFrozen.scaleQ ε (θ y).1 = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨s,k,r⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c q (F x) = SmallFrozen.scaleCoeff ε b := by
    have hscale := SmallFrozen.coeff_scale he.ne' hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (θ x).1) = _ at hscale
    rw [hunit x,← heq] at hscale
    exact hscale
  have hleft := A.hasFDerivAt.comp x
    ((entrance_pressure_operator_smooth q t d₀ g x h hz hg hn ha).differentiableAt
      (by simp)).hasFDerivAt
  have ht := ((timeColumnOp_smooth e (θ x) hr.self_of_nhds hn).differentiableAt
    (by simp)).hasFDerivAt
  have hright := B.hasFDerivAt.comp x (ht.comp x (hθ.differentiableAt (by simp)).hasFDerivAt)
  have heq' : A ∘ P =ᶠ[𝓝 x] B ∘ timeColumnOp e ∘ θ := by
    filter_upwards [hr] with y hy
    have hcov := timeColumn_test_covariance e b (θ y) ε he.ne' hy w
    rw [← hc,timeColumnOp_value] at hcov
    change frozenFineCLM (c q (F x)) (fine (actualTimeRows (e.scaled ε)
      (SmallFrozen.scaleQ ε (θ y).1) (g y) (lowerClockSlope t g y) w)) = _ at hcov
    rw [hunit y,← heq] at hcov
    change lowerNonJFineMap (c q (F x)) (entrancePressureOperator q t d₀ g y
      (Pi.single none w)) = _
    rw [entrance_time_rows_value]
    exact congrArg Prod.fst hcov
  exact DFunLike.congr_fun (hleft.unique (hright.congr_of_eventuallyEq heq')) (Cartesian.e i)

theorem lower_time_column_uniform (e : Eigen) {K : Set InterceptParam}
    (hK : IsCompact K) (hr : ∀ θ ∈ K, (symbols e).RegularAt θ.1)
    (hg : ∀ θ ∈ K, θ.2.1 ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ K, ‖fderiv ℝ (timeColumnOp e) θ‖ ≤ B := by
  have h : ContinuousOn (fun θ => ‖fderiv ℝ (timeColumnOp e) θ‖) K := by
    intro θ hθ
    exact (((timeColumnOp_smooth e θ (hr θ hθ) (hg θ hθ)).fderiv_right (m := ∞)
      (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨b,hb⟩ := (hK.image_of_continuousOn h).bddAbove
  exact ⟨max 0 b,le_max_left _ _,fun θ hθ => (hb ⟨θ,hθ,rfl⟩).trans (le_max_right _ _)⟩

/-- Outside the core the two half powers are charged to the local
spacing lower bound ρ. There is no condition on the derivative of
the multiplier, the order of the weight or the sign of compression. -/
theorem entrance_lower_nonJ_time_exterior
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ)
    (m ε K B : ℝ) (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (heq : q.e = e.scaled ε) (hα : 0 < α.length) (hN : α.length ≤ N)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ k : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy k) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y)))) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := lowerClockSlope t g
    let θ : Point → InterceptParam := fun y => (LowerMatrix.normalized ε (z y),g y,a y)
    let b := (symbols e).coeff (θ x).1
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let W := entranceWordColumn q t d₀ g α
    let Z := G.Z W p
    let L := Ring.inverse (f.lowerClockMatrix p (a x))
    let N₀ := f.lowerClockMatrix p (a x) - f.m p • f.M p
    let u := m ^ power α
    let S := pulledScaledSize q F ε N m x
    let U := (8/3 : ℝ) * Real.sqrt ‖f.A p‖ *
      (u * Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x))
    let C := |g x| * (α.count none : ℝ) * ‖frozenFineCLM b‖ * K * B
    ‖fderiv ℝ (timeColumnOp e) (θ x)‖ ≤ K →
    ‖step none θ x‖ ≤ B →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a x i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ q.J p →
      u^2 * |2 * f.A p (N₀ Z) (L (lowerTimeSingleton q t d₀ g x α))| ≤ U*(C*S)/ρ := by
  intro F p z a θ b G f W Z L N₀ u S U C hK hB hs htilt hd hmult ρ hρ hρJ
  let σ := Real.sqrt (q.J p)
  let w := pulledStateJet q F α x
  let T := fderiv ℝ (timeColumnOp e) (θ x) (step none θ x)
  let E := lowerTimeSingleton q t d₀ g x α
  let τ := Real.sqrt ((17/9:ℝ) * affineLowerCurrent G W t d₀ g .t x)
  let a₀ := (8/3:ℝ) * Real.sqrt ‖f.A p‖
  let A := |2 * f.A p (N₀ Z) (L E)|
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hj : 0 < q.J p := hρ.trans_le hρJ
  have hσ_sq : σ^2 = q.J p := Real.sq_sqrt hj.le
  have hK₀ : 0 ≤ K := (norm_nonneg (fderiv ℝ (timeColumnOp e) (θ x))).trans hK
  have hB₀ : 0 ≤ B := (norm_nonneg (step none θ x)).trans hB
  have hC : 0 ≤ C := by unfold C; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hT : ‖T‖ ≤ K*B :=
    ((fderiv ℝ (timeColumnOp e) (θ x)).le_opNorm _).trans
      (mul_le_mul hK hB (norm_nonneg _) hK₀)
  have hvec : ‖E‖ ≤ C*‖inputUnits ε w‖ := by
    change ‖lowerNonJFineMap (c q (F x)) (g x • (-(α.count none : ℝ) •
      step none (entrancePressureOperator q t d₀ g) x (Pi.single none w)))‖ ≤ _
    rw [map_smul,map_smul,lower_time_column_derivative q e t d₀ g x none w he heq
      h hz hg hn ha hr,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α.count none) : (0:ℝ) ≤ ↑(α.count none))]
    have hs₀ := (T.le_opNorm (inputUnits ε w)).trans
      (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    have h₁ := (norm_fst_le (frozenFineCLM b (T (inputUnits ε w)))).trans
      (((frozenFineCLM b).le_opNorm _).trans (mul_le_mul_of_nonneg_left hs₀ (norm_nonneg _)))
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α.count none))) (abs_nonneg (g x))).trans_eq
      (by unfold C; ring)
  have hw : u*(σ*‖inputUnits ε w‖) ≤ S :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inputUnits_norm ε he.le he₁ w)
      hσ) hu).trans (pulled_scaled_geometry_and_state q F ε x hm hj.le hJ hα hN).2
  have hE : u*(σ*‖E‖) ≤ C*S := by
    calc
      _ ≤ u*(σ*(C*‖inputUnits ε w‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvec hσ) hu
      _ = C*(u*(σ*‖inputUnits ε w‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hC
  have hdual : σ*A ≤ a₀*τ*‖E‖ :=
    lower_nonJ_test_from_time_mass G W t d₀ g x E h.valid.ambient hs htilt hd hmult hj
  apply (le_div_iff₀ hρ).mpr
  change u^2 * A * ρ ≤ _
  calc
    _ ≤ u^2 * A * σ^2 := mul_le_mul_of_nonneg_left (hρJ.trans_eq hσ_sq.symm)
      (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    _ = (u^2*σ) * (σ*A) := by ring
    _ ≤ (u^2*σ) * (a₀*τ*‖E‖) := mul_le_mul_of_nonneg_left hdual (mul_nonneg (sq_nonneg _) hσ)
    _ = U * (u*(σ*‖E‖)) := by unfold U a₀ τ; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE hU

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.lower_unit_slope_uniform
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_nonJ_time_eighth
#print axioms MHDFourCusp.MHD.PressureWord.Top.lower_time_column_uniform
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_nonJ_time_exterior

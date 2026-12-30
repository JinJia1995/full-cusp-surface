import MHDFourCusp.TiltedLowerLowTime
import MHDFourCusp.EntranceSpatialSideDerivative
import MHDFourCusp.EntranceSpatialNativeDerivative

/-! # The spatial slots in the lower time and space singletons

We keep all coefficient directions, including the time direction, in
one sum. A spatial input replaces one letter by a spatial letter. Its
power never increases, even at the cutoff. The first fine image is M
applied to an input which we estimate before applying M.

The derivative of the normal residual slot is small because its only
undifferentiated spacing occurs in the product J σ. In a transverse
slot the spacing derivative is bounded by a constant times ε + √J.
The ε term uses the lower mass without its spacing factor and an
eighth of the normal square. The other terms use the packed density.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open Recovery.Product
open PressureRows (Chart Eigen Axis D dy db clockChange HasD)
open Divergence (dt)
open scoped ContDiff

def lowerSpatialRows (q : Chart) (F : Point → Point) (x : Point) (α : Word) : Rows :=
  let z := state q ∘ F
  let O := operator q.e ∘ z
  let W := fun i : Index => jet (α.erase i) (gradient z) x
  Neg.neg (∑ i : Index, α.count i • step i O x (spatialMask (W i)))

/-- This identifies the spatial rows before the frozen projection.
The second term consists solely of the time inputs of the noncentral
singletons. -/
theorem entrance_lower_clock_other_spatial (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hgn : g x ≠ 0)
    (ha : ∀ a : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy a) g y) x) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let P := entrancePressureOperator q t d₀ g
    let W := fun i : Index => jet (α.erase i) (gradient z) x
    (-clockOther α P z x) = lowerSpatialRows q F x α -
      ∑ i ∈ Finset.univ.erase (none : Index), α.count i • step i P x (timeMask (W i)) := by
  intro F z P W
  have hr := entrance_clock_other_spatial_split q t d₀ g x α h hz hg hgn ha
  rw [hr]
  unfold lowerSpatialRows
  dsimp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (none : Index))]
  simp only [nsmul_add,Finset.sum_add_distrib]
  abel

structure LowerSpatialFrozen (q : Chart) (p : Point) (ε P : ℝ) : Prop where
  one : 1 ≤ P
  M : ‖(c q p).M‖ ≤ P
  D : ∀ k, ‖(c q p).D k‖ ≤ P
  C : ∀ k, ‖(c q p).C k‖ ≤ P
  ell : ‖q.e.ℓ‖ ≤ P/ε
  R : ‖(c q p).R‖ ≤ P*ε

/-- Only first derivatives of actual coefficients occur. In particular
no bound for a commutator or a positive order word is part of this
assumption. The first five derivative bounds are in physical units.
The last three are evaluated on the normalized chart. -/
structure LowerSpatialBounds (q : Chart) (e : Eigen) (F : Point → Point)
    (x : Point) (ε P : ℝ) : Prop where
  coeff : LowerSpatialFrozen q (F x) ε P
  shift : ∀ i, |step i (fun y => q.J (F y) * (c q (F y)).σ) x| ≤ P*ε
  matrix : ∀ i, ‖step i (fun y => (c q (F y)).M) x‖ ≤ P*ε
  side : ∀ i k, ‖step i (fun y => (c q (F y)).D k) x‖ ≤ P*ε
  vector : ∀ i, ‖step i (fun y => (c q (F y)).R) x‖ ≤ P*ε^2
  spacing : ∀ i, |step i (q.J ∘ F) x| ≤ P*(ε+Real.sqrt (q.J (F x)))
  spatial : ∀ i, ‖step i (operator e ∘ LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ P
  slope : ∀ k, ‖sideSlopeOp e k (LowerMatrix.normalized ε (state q (F x)))‖ ≤ P
  slopeDeriv : ∀ i k, ‖step i (sideSlopeOp e k ∘ LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ P

def lowerSpatialPre (b : TimeCoeff) : Rows →L[ℝ] State :=
  lowerNonJFineMap (omitFinalM b)

theorem lowerSpatialPre_apply (b : TimeCoeff) (r : Rows) :
    lowerSpatialPre b r = (extract r).v + ∑ i, b.C i ((extract r).compat i) := by
  rw [lowerSpatialPre,lowerNonJFineMap_apply]
  rfl

theorem lowerSpatialPre_image (b : TimeCoeff) (r : Rows) :
    lowerNonJFineMap b r = b.M (lowerSpatialPre b r) := by
  rw [lowerSpatialPre_apply,lowerNonJFineMap_apply]

private theorem lowerSpatialPre_norm (b : TimeCoeff) (P : ℝ)
    (hP : 0 ≤ P) (hC : ∀ i, ‖b.C i‖ ≤ P) (r : Rows) :
    ‖lowerSpatialPre b r‖ ≤ (1+2*P)*‖r‖ := by
  have hn : ‖fine r‖ ≤ ‖r‖ := (norm_fst_le r.2).trans (norm_snd_le r)
  exact (omitFinalM_norm b P hP hC (fine r)).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))

private theorem normal_residual_formula (b c₀ : TimeCoeff) (r : H) :
    let ξ : Grad Q := Pi.single normalIndex ((0,0,r) : Q)
    let X := fun j => StripNorm.column (ξ (index j))
    lowerSpatialPre b (assemble (StripNorm.rowError c₀ X)) =
      (c₀.J*c₀.σ) • r.1 + c₀.M r.1 -
        c₀.ℓ (c₀.M r.1 + ∑ k, c₀.D k (r.2 k)) • c₀.R + ∑ k, b.C k (r.2 k) := by
  intro ξ X
  have ht : X .t = SmallFrozen.residualOnly 0 0 := by
    change StripNorm.column ((Pi.single normalIndex ((0,0,r) : Q) : Grad Q) none) = _
    rw [Pi.single_eq_of_ne (by simp [normalIndex])]
    rfl
  have ha : X .a = SmallFrozen.residualOnly r.1 r.2 := by
    change StripNorm.column ((Pi.single normalIndex ((0,0,r) : Q) : Grad Q) normalIndex) = _
    rw [Pi.single_eq_same]
    rfl
  have hy (k : Axis) : X (.y k) = SmallFrozen.residualOnly 0 0 := by
    change StripNorm.column ((Pi.single normalIndex ((0,0,r) : Q) : Grad Q) (sideIndex k)) = _
    rw [Pi.single_eq_of_ne (by simp [normalIndex,sideIndex])]
    rfl
  rw [lowerSpatialPre_apply,extract_assemble]
  simp only [StripNorm.rowError,Column.Coeff.along,ht,ha,hy,Column.Coeff.s,
    SmallFrozen.residualOnly,Pi.zero_apply,mul_zero,zero_smul,map_zero,
    Finset.sum_const_zero,zero_sub,neg_smul,sub_zero,zero_add,add_zero,smul_zero,
    smul_smul,sub_eq_add_neg,neg_zero]

private theorem normal_residual_step (q : Chart) (F : Point → Point) (x : Point)
    (i : Index) (r : H) (h : PressureWord.Smooth q (F x))
    (hF : DifferentiableAt ℝ F x) (hz : ContDiffAt ℝ ∞ (state q ∘ F) x) :
    let b := c q (F x)
    let s := fun y => q.J (F y) * (c q (F y)).σ
    let M := fun y => (c q (F y)).M
    let B := fun k y => (c q (F y)).D k
    let R := fun y => (c q (F y)).R
    let ξ : Grad Q := Pi.single normalIndex ((0,0,r) : Q)
    lowerSpatialPre b (step i (operator q.e ∘ state q ∘ F) x ξ) =
      step i s x • r.1 + step i M x r.1 -
        (q.e.ℓ (step i M x r.1 + ∑ k, step i (B k) x (r.2 k)) • R x +
          q.e.ℓ (M x r.1 + ∑ k, B k x (r.2 k)) • step i R x) := by
  intro b s M B R ξ
  let v := Cartesian.e i
  have hs : DifferentiableAt ℝ s x :=
    ((h.frame.J.mul h.frame.drift).differentiableAt le_rfl).comp x hF
  have hM : DifferentiableAt ℝ M x := (h.frame.M.differentiableAt le_rfl).comp x hF
  have hD (k : Axis) : DifferentiableAt ℝ (B k) x :=
    ((h.frame.D k).differentiableAt le_rfl).comp x hF
  have hR : DifferentiableAt ℝ R x := (h.frame.R.differentiableAt le_rfl).comp x hF
  have hm := (HasD.eval hM v).apply (HasD.const x v r.1)
  have hd := HasD.sum fun k => (HasD.eval (hD k) v).apply (HasD.const x v (r.2 k))
  have hσ := (HasD.eval hs v).smul (HasD.const x v r.1)
  have hℓ := ((hm.add hd).linear q.e.ℓ).smul (HasD.eval hR v)
  have hright := (((hσ.add hm).sub hℓ).add (HasD.const x v (∑ k, b.C k (r.2 k))))
  have hop := ((op_smooth h.regular).comp x hz).differentiableAt (by simp)
  have hleft := ((HasD.eval hop v).linear (ContinuousLinearMap.apply ℝ Rows ξ)).linear
    (lowerSpatialPre b)
  have he := hleft.unique (hright.congr (Filter.Eventually.of_forall fun y =>
    (normal_residual_formula b (c q (F y)) r).symm))
  simpa only [map_zero,smul_zero,add_zero] using he

private theorem normal_residual_bound (q : Chart) (e : Eigen) (F : Point → Point)
    (x : Point) (i : Index) (r : H) {P ε : ℝ} (he : 0 < ε)
    (h : PressureWord.Smooth q (F x)) (hF : DifferentiableAt ℝ F x)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x) (hb : LowerSpatialBounds q e F x ε P) :
    let ξ : Grad Q := Pi.single normalIndex ((0,0,r) : Q)
    ‖lowerSpatialPre (c q (F x)) (step i (operator q.e ∘ state q ∘ F) x ξ)‖ ≤
      (2*P+6*P^3) * ε * ‖r‖ := by
  intro ξ
  let s := fun y => q.J (F y) * (c q (F y)).σ
  let M := fun y => (c q (F y)).M
  let B := fun k y => (c q (F y)).D k
  let R := fun y => (c q (F y)).R
  have hP := zero_le_one.trans hb.coeff.one
  have hsum (A : State →L[ℝ] State) (C : Axis → State →L[ℝ] State)
      {D : ℝ} (hA : ‖A‖ ≤ D) (hC : ∀ k, ‖C k‖ ≤ D) :
      |q.e.ℓ (A r.1 + ∑ k, C k (r.2 k))| ≤ (P/ε) * (3*D*‖r‖) := by
    have hD : 0 ≤ D := (norm_nonneg A).trans hA
    have ha : ‖A r.1‖ ≤ D*‖r‖ :=
      (A.le_opNorm _).trans (mul_le_mul hA (norm_fst_le r) (norm_nonneg _) hD)
    have hc (k : Axis) : ‖C k (r.2 k)‖ ≤ D*‖r‖ :=
      ((C k).le_opNorm _).trans (mul_le_mul (hC k)
        ((norm_le_pi_norm r.2 k).trans (norm_snd_le r)) (norm_nonneg _) hD)
    have hv : ‖A r.1 + ∑ k, C k (r.2 k)‖ ≤ 3*D*‖r‖ := by
      rw [Fin.sum_univ_two]
      exact (norm_add_le _ _).trans ((add_le_add ha
        ((norm_add_le _ _).trans (add_le_add (hc 0) (hc 1)))).trans_eq (by ring))
    rw [← Real.norm_eq_abs]
    exact (q.e.ℓ.le_opNorm _).trans (mul_le_mul hb.coeff.ell hv (norm_nonneg _) (by positivity))
  have hmain : ‖step i s x • r.1 + step i M x r.1‖ ≤ 2*P*ε*‖r‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul (hb.shift i) (norm_fst_le r) (norm_nonneg _) (by positivity))
      (((step i M x).le_opNorm _).trans (mul_le_mul (hb.matrix i) (norm_fst_le r)
        (norm_nonneg _) (by positivity)))).trans_eq (by ring)
  have h₁ : ‖q.e.ℓ (step i M x r.1 + ∑ k, step i (B k) x (r.2 k)) • R x‖ ≤
      3*P^3*ε*‖r‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hsum (step i M x) (fun k => step i (B k) x)
      (hb.matrix i) (hb.side i)) hb.coeff.R (norm_nonneg _) (by positivity)).trans_eq
        (by field_simp; ring)
  have h₂ : ‖q.e.ℓ (M x r.1 + ∑ k, B k x (r.2 k)) • step i R x‖ ≤ 3*P^3*ε*‖r‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hsum (M x) (fun k => B k x) hb.coeff.M hb.coeff.D)
      (hb.vector i) (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  rw [normal_residual_step q F x i r h hF hz]
  exact (norm_sub_le _ _).trans ((add_le_add hmain
    ((norm_add_le _ _).trans (add_le_add h₁ h₂))).trans_eq (by ring))

private theorem spatial_pre_units (q : Chart) (e : Eigen) (F : Point → Point)
    (x : Point) (i j : Index) (w : Q) {P ε : ℝ} (he : 0 < ε) (heq : q.e = e.scaled ε)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (F y))))
    (hb : LowerSpatialBounds q e F x ε P) :
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let b := c q (F x)
    let b₁ := (symbols e).coeff (zN x)
    let ξ : Grad Q := Pi.single j w
    let ξN : Grad Q := Pi.single j (inputUnits ε w)
    lowerSpatialPre b (step i (operator q.e ∘ z) x ξ) =
      lowerSpatialPre b₁ (step i (operator e ∘ zN) x ξN) ∧
      ∀ k, ‖b₁.C k‖ ≤ P := by
  intro z zN b b₁ ξ ξN
  have hunit : SmallFrozen.scaleQ ε (zN x) = z x := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
    rcases z x with ⟨s,k,r⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : b = SmallFrozen.scaleCoeff ε b₁ := by
    have h := SmallFrozen.coeff_scale he.ne' hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = _ at h
    rw [hunit,← heq] at h
    exact h
  have hc' : omitFinalM b = SmallFrozen.scaleCoeff ε (omitFinalM b₁) := by rw [hc] <;> rfl
  have hG (v : Rows) : fineTestMap (omitFinalM b) (scaleRows ε 1 v) =
      ε • fineTestMap (omitFinalM b₁) v := by
    rw [hc',fineTestMap_apply,fineTestMap_apply]
    exact row_frozen_fine_scale ε ε 1 (one_mul ε) (omitFinalM b₁) v
  have hS (v : Rows) : fineTestMap (omitFinalM b) (scaleRows 1 ε⁻¹ v) =
      fineTestMap (omitFinalM b₁) v := by
    rw [hc',fineTestMap_apply,fineTestMap_apply,row_frozen_fine_scale ε 1 ε⁻¹
      (inv_mul_cancel₀ he.ne'),one_smul]
  have h := entrance_native_operator_derivative_test q e F x i ε
    (fineTestMap (omitFinalM b)) (fineTestMap (omitFinalM b₁)) hG hS ξ he.ne' heq hz hr
  have he' : gradientUnits ε ξ = ξN := gradientUnits_single ε j w
  rw [he'] at h
  refine ⟨congrArg Prod.fst h,fun k => ?_⟩
  have hk : ‖b.C k‖ ≤ P := hb.coeff.C k
  rw [hc] at hk
  exact hk

private theorem spatial_slot_direct (q : Chart) (e : Eigen) (F : Point → Point)
    (x : Point) (i j : Index) (w : Q) {P ε : ℝ} (he : 0 < ε) (heq : q.e = e.scaled ε)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (F y))))
    (hb : LowerSpatialBounds q e F x ε P) :
    ‖lowerSpatialPre (c q (F x)) (step i (operator q.e ∘ state q ∘ F) x (Pi.single j w))‖ ≤
      (1+2*P)*P*‖inputUnits ε w‖ := by
  let zN := LowerMatrix.normalized ε ∘ state q ∘ F
  let b := (symbols e).coeff (zN x)
  let ξ : Grad Q := Pi.single j (inputUnits ε w)
  have hP := zero_le_one.trans hb.coeff.one
  have hξ : ‖ξ‖ ≤ ‖inputUnits ε w‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun k => ?_)
    by_cases hk : k = j
    · subst k; simp [ξ]
    · simp [ξ,Pi.single_eq_of_ne hk]
  obtain ⟨hv,hC⟩ := spatial_pre_units q e F x i j w he heq hz hr hb
  rw [hv,mul_assoc]
  have hop := ((step i (operator e ∘ zN) x).le_opNorm ξ).trans
    (mul_le_mul (hb.spatial i) hξ (norm_nonneg _) hP)
  exact (lowerSpatialPre_norm b P hP hC _).trans
    (mul_le_mul_of_nonneg_left hop (by positivity))

private theorem side_residual_bound (q : Chart) (e : Eigen) (F : Point → Point)
    (x : Point) (i : Index) (k : Axis) (r : H) {P ε : ℝ} (he : 0 < ε)
    (heq : q.e = e.scaled ε) (hJ : 0 ≤ q.J (F x)) (hJ₁ : q.J (F x) ≤ 1)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (F y))))
    (hb : LowerSpatialBounds q e F x ε P) :
    let ξ : Grad Q := Pi.single (sideIndex k) ((0,0,r) : Q)
    ‖lowerSpatialPre (c q (F x)) (step i (operator q.e ∘ state q ∘ F) x ξ)‖ ≤
      (1+2*P)*(P^2+P) * (ε+Real.sqrt (q.J (F x))) * ‖r‖ := by
  intro ξ
  let zN := LowerMatrix.normalized ε ∘ state q ∘ F
  let b := (symbols e).coeff (zN x)
  let w : Q := (0,0,r)
  let A := sideSlopeOp e k ∘ zN
  let j := q.J (F x)
  let dj := step i (q.J ∘ F) x
  have hP := zero_le_one.trans hb.coeff.one
  have hunit : inputUnits ε w = w := by simp [w]
  have hzero : interceptGeometry w = 0 := by simp [interceptGeometry,w]
  have hw : ‖w‖ = ‖r‖ := by simp [w,Prod.norm_def]
  have hj : |j| ≤ ε+Real.sqrt j := by
    rw [abs_of_nonneg hJ]
    exact (Real.le_sqrt_of_sq_le (by nlinarith only [hJ,hJ₁])).trans (le_add_of_nonneg_left he.le)
  have hsplit := side_fine_direction_split e k zN x i w
    ((LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz) hr.self_of_nhds
  dsimp only at hsplit
  rw [hzero,map_zero (step i (sideInterceptOp e k ∘ zN) x),add_zero] at hsplit
  obtain ⟨hv,hC⟩ := spatial_pre_units q e F x i (sideIndex k) w he heq hz hr hb
  rw [hunit] at hv
  change ‖lowerSpatialPre (c q (F x)) (step i (operator q.e ∘ state q ∘ F) x
    (Pi.single (sideIndex k) w))‖ ≤ _
  rw [hv]
  change ‖(frozenFineCLM (omitFinalM b) (fine
    (step i (operator e ∘ zN) x (Pi.single (sideIndex k) w)))).1‖ ≤ _
  rw [hsplit]
  have h₁ : ‖dj • A x w‖ ≤ P*(ε+Real.sqrt j)*(P*‖r‖) := by
    rw [norm_smul,Real.norm_eq_abs,← hw]
    exact mul_le_mul (hb.spacing i) ((A x).le_of_opNorm_le (hb.slope k) w)
      (norm_nonneg _) (by positivity)
  have h₂ : ‖j • step i A x w‖ ≤ (ε+Real.sqrt j)*(P*‖r‖) := by
    rw [norm_smul,Real.norm_eq_abs,← hw]
    exact mul_le_mul hj ((step i A x).le_of_opNorm_le (hb.slopeDeriv i k) w)
      (norm_nonneg _) (by positivity)
  exact (omitFinalM_norm b P hP hC _).trans ((mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (by positivity)).trans_eq (by ring))

def spatialResidualCost (P : ℝ) := (2*P+6*P^3) + (1+2*P)*(P^2+P)
def spatialSlotCost (P : ℝ) := (1+2*P)*P + spatialResidualCost P
def spatialWordCost (α : Word) (P : ℝ) := ((α.length : ℝ)*3) * spatialSlotCost P

private theorem spatial_slot_bound (q : Chart) (e : Eigen) (F : Point → Point)
    (x : Point) (i : Index) (j : Fin 3) (w : Q) {P ε : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hJ : q.J (F x) ≤ 1) (h : PressureWord.Smooth q (F x)) (hF : DifferentiableAt ℝ F x)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (F y))))
    (hb : LowerSpatialBounds q e F x ε P) :
    let ξ : Grad Q := Pi.single (some j) w
    let v := SmallDensity.scaled ε w
    let r := w.2.2
    ‖lowerSpatialPre (c q (F x)) (step i (operator q.e ∘ state q ∘ F) x ξ)‖ ≤
      (1+2*P)*P*‖v - Frame.πH (Fin 2) State v‖ +
      spatialResidualCost P * (ε+Real.sqrt (q.J (F x))) * ‖r‖ := by
  intro ξ v r
  let L := step i (operator q.e ∘ state q ∘ F) x
  let b := c q (F x)
  let u : Q := (w.1,w.2.1,0)
  let y : Q := (0,0,r)
  have hP := zero_le_one.trans hb.coeff.one
  have hξ : ξ = Pi.single (some j) u + Pi.single (some j) y := by
    funext k
    by_cases hk : k = some j
    · subst k; simp [ξ,u,y,r,Prod.mk_add_mk]
    · simp [ξ,Pi.single_eq_of_ne hk]
  have hu : ‖inputUnits ε u‖ ≤ ‖v - Frame.πH (Fin 2) State v‖ := by
    rw [Frame.complement]
    change ‖(ε • w.1,ε • w.2.1,(0:H))‖ ≤ ‖(w.1,ε • w.2.1,(0:H))‖
    simp only [Prod.norm_def]
    apply max_le_max _ le_rfl
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_of_le_one_left (norm_nonneg _) he₁
  have hj : some j = normalIndex ∨ ∃ k, some j = sideIndex k := by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨0,rfl⟩
    · exact Or.inr ⟨1,rfl⟩
  have hy : ‖lowerSpatialPre b (L (Pi.single (some j) y))‖ ≤
      spatialResidualCost P * (ε+Real.sqrt (q.J (F x))) * ‖r‖ := by
    unfold spatialResidualCost
    rcases hj with hj | ⟨k,hj⟩
    · rw [hj]
      refine (normal_residual_bound q e F x i r he h hF hz hb).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
        he.le (by positivity)) (norm_nonneg _)
    · rw [hj]
      refine (side_residual_bound q e F x i k r he heq h.valid.positive.le hJ hz hr hb).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity)) (norm_nonneg _)
  rw [hξ,map_add,map_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((spatial_slot_direct q e F x i (some j) u he heq hz hr hb).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))) hy)

private theorem spatial_slot_sum (q : Chart) (F : Point → Point) (x : Point) (α : Word)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x) {r B : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ α, ∀ j : Fin 3,
      r * ‖lowerSpatialPre (c q (F x)) (step i (operator q.e ∘ state q ∘ F) x
        (Pi.single (some j) (pulledStateJet q F (some j :: α.erase i) x)))‖ ≤ B) :
    r * ‖lowerSpatialPre (c q (F x)) (lowerSpatialRows q F x α)‖ ≤
      ((α.length:ℝ)*3)*B := by
  let z := state q ∘ F
  let O := operator q.e ∘ z
  let T := lowerSpatialPre (c q (F x))
  let W := fun i : Index => jet (α.erase i) (gradient z) x
  let y := fun i : Index => T (step i O x (spatialMask (W i)))
  have hmask (ξ : Grad Q) :
      spatialMask ξ = ∑ j : Fin 3, Pi.single (some j) (ξ (some j)) := by
    funext k
    cases k <;> simp [spatialMask,Finset.sum_apply,Pi.single_apply]
  have hw (i : Index) (j : Fin 3) :
      W i (some j) = pulledStateJet q F (some j :: α.erase i) x := by
    change jet (α.erase i) (gradient z) x (some j) = jet (some j :: α.erase i) z x
    rw [jet_gradient hz,jet_cons]
  have hy (i : Index) (hi : i ∈ α) : r * ‖y i‖ ≤ 3*B := by
    unfold y
    rw [hmask,map_sum,map_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _ : Fin 3, B := Finset.sum_le_sum fun j _ => by rw [hw]; exact h i hi j
      _ = _ := by simp
  have hrows : T (lowerSpatialRows q F x α) = -(∑ i, α.count i • y i) := by
    simp only [lowerSpatialRows,T,y,O,W,z,map_neg,map_sum,map_nsmul]
  change r * ‖T (lowerSpatialRows q F x α)‖ ≤ _
  rw [hrows,norm_neg]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr).trans ?_
  rw [Finset.mul_sum,← Recovery.count_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ α
  · rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α.count i) : (0:ℝ) ≤ ↑(α.count i)),mul_left_comm r,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hy i hi) (Nat.cast_nonneg _)
  · simp [List.count_eq_zero_of_not_mem hi]

private theorem spatial_replacement (α : Word) (i : Index) (j : Fin 3) (hi : i ∈ α) :
    let β := some j :: α.erase i
    β.length = α.length ∧ power β ≤ power α := by
  intro β
  have hlen : β.length = α.length := by
    simp only [β,List.length_cons,(Recovery.removed hi rfl).1]
  refine ⟨hlen,power_mono ?_⟩
  have hcnt : β.count none ≤ α.count none := by
    rw [show β = some j :: α.erase i from rfl,List.count_cons_of_ne (by simp)]
    exact (Recovery.removed hi rfl).2
  have hc : (β.count none : ℝ) ≤ α.count none := by exact_mod_cast hcnt
  unfold degree Weights.degree
  rw [hlen]
  linarith

/-- Direct weak estimate for the exterior. Only the packed density
is needed. The lower unweighted mass never enters this estimate. -/
theorem lower_spatial_source_weak
    (q : Chart) (e : Eigen) (F : Point → Point) (x : Point) (α : Word)
    (N : ℕ) {m ε P : ℝ} (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε) (hN : α.length ≤ N)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (F y))))
    (hb : LowerSpatialBounds q e F x ε P) :
    let S := pulledScaledSize q F ε N m x
    let b := c q (F x)
    let Y := lowerSpatialPre b (lowerSpatialRows q F x α)
    m ^ power α * (Real.sqrt (q.J (F x)) * ‖Y‖) ≤ spatialWordCost α P * S := by
  intro S b Y
  let r := m ^ power α
  let σ := Real.sqrt (q.J (F x))
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hP := zero_le_one.trans hb.coeff.one
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  rw [← mul_assoc,spatialWordCost,mul_assoc ((α.length : ℝ)*3)]
  refine spatial_slot_sum q F x α hz (mul_nonneg hr₀ hσ) ?_
  intro i hi j
  let β := some j :: α.erase i
  let w := pulledStateJet q F β x
  obtain ⟨hlen,hpow⟩ := spatial_replacement α i j hi
  have hβ : 0 < β.length := by simp [β]
  have hβN : β.length ≤ N := hlen.le.trans hN
  have hw := (pulled_scaled_geometry_and_state q F ε x hm (hm.le.trans hmin) hJ hβ hβN).2
  have hw' : r * σ * ‖inputUnits ε w‖ ≤ S := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (inputUnits_norm ε he.le he₁ w) hσ) hr₀).trans
        (weaken hm (hmin.trans hJ) hpow (by positivity) hw)
  have hc : (1+2*P)*P ≤ spatialSlotCost P :=
    le_add_of_nonneg_right (by unfold spatialResidualCost; positivity)
  refine (mul_le_mul_of_nonneg_left
    (spatial_slot_direct q e F x i (some j) w he heq hz hr hb) (mul_nonneg hr₀ hσ)).trans ?_
  rw [mul_left_comm (r*σ)]
  exact (mul_le_mul_of_nonneg_left hw' (by positivity)).trans
    (mul_le_mul_of_nonneg_right hc hS)

/-- The only term in the strong bound which uses the unweighted mass
carries ε. Each replacement word stays strictly below N. -/
theorem entrance_lower_spatial_source_core
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ)
    {e : Eigen} {ε m M L P : ℝ} {K : Set Q}
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hN : α.length < N) (ht : t dt = 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hF : DifferentiableAt ℝ (affineClock t d₀ g) x)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hb : LowerSpatialBounds q e (affineClock t d₀ g) x ε P) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let a := lowerClockSlope t g x
    let H₀ := lowerWordMass q t d₀ g cut ν x N m
    let S := pulledScaledSize q F ε N m x
    let Y := lowerSpatialPre (c q p) (lowerSpatialRows q F x α)
    (∀ k : Axis, PressureEnergy.axis (f.U p) k.succ ≤ 7/4) →
    (∑ k, |a k| ≤ 1/4) →
    (∀ k : Axis, |G.d k p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ^ power α * ‖Y‖ ≤
      spatialWordCost α P * (S + ε * (lowerWordCost M L * (Real.sqrt H₀+S))) := by
  intro F p G f a H₀ S Y hs htilt hd hmult
  let u := m ^ power α
  let σ := Real.sqrt (q.J p)
  let Z := lowerWordCost M L * (Real.sqrt H₀+S)
  let C := (1+2*P)*P
  let D₀ := spatialResidualCost P
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hP := zero_le_one.trans hb.coeff.one
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D₀ := by unfold D₀ spatialResidualCost; positivity
  have hL : 0 ≤ lowerWordCost M L := Real.sqrt_nonneg _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := mul_nonneg hL (add_nonneg (Real.sqrt_nonneg _) hS)
  rw [spatialWordCost,mul_assoc ((α.length:ℝ)*3)]
  refine spatial_slot_sum q F x α hz hu ?_
  intro i hi j
  let β := some j :: α.erase i
  let w := pulledStateJet q F β x
  let v := SmallDensity.scaled ε w
  let Δ := ‖v - Frame.πH (Fin 2) State v‖
  let T := lowerTiltedMass G (entranceWordColumn q t d₀ g β) p a
  obtain ⟨hlen,hpow⟩ := spatial_replacement α i j hi
  have hβ : 0 < β.length := by simp [β]
  have hβN : β.length < N := hlen.le.trans_lt hN
  have hmem : β ∈ Hierarchy.lower N :=
    Finset.mem_erase.mpr ⟨List.ne_nil_of_length_pos hβ,StripNorm.mem_lowWords.mpr hβN⟩
  have hmass : m ^ power β * Real.sqrt T ≤ Real.sqrt H₀ := by
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun γ => (m ^ power γ * Real.sqrt
      (lowerTiltedMass G (entranceWordColumn q t d₀ g γ) p a))^2)
      (fun _ _ => sq_nonneg _) hmem
  have hrec := entrance_lower_word_recovery q t d₀ g cut ν x β N m hm he he₁ heq hTest hK
    hβ hβN.le ht hJ hv hInv hz hs htilt hd hmult
  have hstate : u*‖w.2.2‖ ≤ Z :=
    (weaken hm (hmin.trans hJ) hpow (norm_nonneg _) hrec.2.1).trans
      (mul_le_mul_of_nonneg_left (add_le_add hmass le_rfl) hL)
  have hw := pulled_scaled_geometry_and_state q F ε x hm (hm.le.trans hmin) hJ hβ hβN.le
  have hgeo : u*Δ ≤ S := weaken hm (hmin.trans hJ) hpow (norm_nonneg _) hw.1
  have hweak : u*(σ*‖w.2.2‖) ≤ S := by
    have hw' : ‖w.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' hσ) hu).trans
      (weaken hm (hmin.trans hJ) hpow (by positivity) hw.2)
  refine (mul_le_mul_of_nonneg_left
    (spatial_slot_bound q e F x i j w he he₁ heq hJ h hF hz hr hb) hu).trans ?_
  change u * (C*Δ + D₀*(ε+σ)*‖w.2.2‖) ≤ (C+D₀)*(S+ε*Z)
  calc
    _ = C*(u*Δ) + D₀*(ε*(u*‖w.2.2‖) + u*(σ*‖w.2.2‖)) := by ring
    _ ≤ C*S + D₀*(ε*Z + S) := add_le_add (mul_le_mul_of_nonneg_left hgeo hC)
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hstate he.le) hweak) hD)
    _ ≤ _ := by linarith only [mul_nonneg hC (mul_nonneg he.le hZ)]

/-- Split an upper bound on a norm without introducing a quotient by
the vector norm. The case of zero total budget is included. -/
private theorem spatial_budget_split (v : State) {u b d : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h : u*‖v‖ ≤ b+d) :
    ∃ w z : State, v = w+z ∧ u*‖w‖ ≤ b ∧ u*‖z‖ ≤ d := by
  by_cases h0 : b+d = 0
  · refine ⟨v,0,by simp,h.trans (by linarith only [h0,hb]),by simpa using hd⟩
  have hpos : 0 < b+d := lt_of_le_of_ne (add_nonneg hb hd) (Ne.symm h0)
  have hpart (a : ℝ) (ha : 0 ≤ a) : u*‖(a/(b+d)) • v‖ ≤ a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ha hpos.le),mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h (div_nonneg ha hpos.le)).trans_eq
      (div_mul_cancel₀ _ h0)
  refine ⟨(b/(b+d)) • v,(d/(b+d)) • v,?_,hpart b hb,hpart d hd⟩
  rw [← add_smul,← add_div,div_self h0,one_smul]

/-- A two-region estimate for every lower word. The first bound takes
exactly an eighth of the normal square on the core. Only the term with
coefficient η ε uses the lower mass without J. The second bound on
the exterior uses the actual lower time current and the packed size. -/
theorem entrance_lower_nonJ_spatial
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ)
    {e : Eigen} {ε m M H P : ℝ} {K : Set Q}
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M H)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hN : α.length < N) (ht : t dt = 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hF : DifferentiableAt ℝ (affineClock t d₀ g) x)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt
      (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hb : LowerSpatialBounds q e (affineClock t d₀ g) x ε P) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let a := lowerClockSlope t g x
    let W := entranceWordColumn q t d₀ g α
    let Z := G.Z W p
    let V := f.M p Z
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let u := m ^ power α
    let E := lowerNonJFineMap (c q p) (g x • lowerSpatialRows q F x α)
    let work := u^2 * |2 * f.A p (N₀ Z) (L E)|
    let H₀ := lowerWordMass q t d₀ g cut ν x N m
    let S := pulledScaledSize q F ε N m x
    let U := (8/3:ℝ) * Real.sqrt ‖f.A p‖ *
      (u * Real.sqrt ((17/9:ℝ) * affineLowerCurrent G W t d₀ g .t x))
    let C := spatialWordCost α P
    let B := ‖f.M p‖ * (|g x| * C*S)
    (∀ k : Axis, PressureEnergy.axis (f.U p) k.succ ≤ 7/4) →
    (∑ k, |a k| ≤ 1/4) →
    (∀ k : Axis, |G.d k p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    (∀ η : ℝ, 0 < g x → 0 < f.m' p →
      96*‖f.A p‖*ε*(C*lowerWordCost M H)^2 ≤ η*f.m' p →
      work ≤ (g x*f.m' p/8) * (u^2 * f.A p V (L V)) + g x*(η*ε)*(H₀+S^2)
        + U * (m ^ (-(1/2 : ℝ))*B)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ q.J p → work ≤ U*B/ρ) := by
  intro F p G f a W Z V L N₀ u E work H₀ S U C B hs htilt hd hmult
  let Y := lowerSpatialPre (c q p) (lowerSpatialRows q F x α)
  let C₀ := lowerWordCost M H
  have hY : E = f.M p (g x • Y) := by
    change lowerNonJFineMap (c q p) (g x • lowerSpatialRows q F x α) =
      (c q p).M (g x • lowerSpatialPre (c q p) (lowerSpatialRows q F x α))
    rw [lowerSpatialPre_image,map_smul (lowerSpatialPre (c q p))]
  have hu : 0 < u := Real.rpow_pos_of_pos hm _
  have hP := zero_le_one.trans hb.coeff.one
  have hC : 0 ≤ C := by unfold C spatialWordCost spatialSlotCost spatialResidualCost; positivity
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hH₀ : 0 ≤ H₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hU : 0 ≤ U := by unfold U; positivity
  have hΩ : f.U p ∈ Ω := h.valid.ambient
  constructor
  · intro η hg hd' hsmall
    have hy := entrance_lower_spatial_source_core q t d₀ g cut ν x α N
      hm hmin hJ he he₁ heq hTest hK hN ht hv hInv h hF hz hr hb hs htilt hd hmult
    have ht₀ : u * ‖g x • Y‖ ≤
        g x*ε*(C*C₀)*(Real.sqrt H₀+S) + |g x| * C*S := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hg,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left
        (show u*‖Y‖ ≤ C*(S+ε*(C₀*(Real.sqrt H₀+S))) from hy) hg.le).trans_eq (by ring)
    obtain ⟨w,z,hwz,hw,hz'⟩ := spatial_budget_split _ (by positivity) (by positivity) ht₀
    let T := H₀ / u^2
    have hT : 0 ≤ T := div_nonneg hH₀ (sq_nonneg _)
    have hT' : u^2*T = H₀ := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (by positivity)
    have hsqrt : u * Real.sqrt T = Real.sqrt H₀ := by
      rw [← hT',Real.sqrt_mul (sq_nonneg u),Real.sqrt_sq hu.le]
    have hw' : u*‖w‖ ≤ g x*ε*(C*C₀)*(u*Real.sqrt T+S) := by rwa [hsqrt]
    have hpay : u^2 * |2 * f.A p (N₀ Z) (L (f.M p w))| ≤
        (g x*f.m' p/8)*(u^2*f.A p V (L V)) + g x*(η*ε)*(u^2*T+S^2) :=
      f.lower_nonJ_eighth p a hΩ hs htilt hmult Z w hu.le hg hd' he.le hT hsmall hw'
    rw [hT'] at hpay
    have hstrong : m ^ (power α - (0:ℝ)) * ‖f.M p z‖ ≤ B := by
      rw [sub_zero]
      exact (mul_le_mul_of_nonneg_left ((f.M p).le_opNorm z) hu.le).trans
        ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)))
    have hrem : u^2 * |2 * f.A p (N₀ Z) (L (f.M p z))| ≤ U * (m ^ (-(1/2 : ℝ))*B) := by
      have hsrc := lower_nonJ_work_from_strong G W t d₀ g x (f.M p z) m (power α) 0 B
        hm hΩ hs htilt hd hmult hmin hstrong
      rw [zero_sub] at hsrc
      exact hsrc.trans_eq (by unfold U u; ring)
    unfold work
    rw [hY,hwz,map_add,map_add,map_add,mul_add]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg u)).trans
      ((mul_add _ _ _).le.trans (add_le_add hpay hrem))
  · intro ρ hρ hρJ
    let σ := Real.sqrt (q.J p)
    let τ := Real.sqrt ((17/9:ℝ) * affineLowerCurrent G W t d₀ g .t x)
    let a₀ := (8/3:ℝ) * Real.sqrt ‖f.A p‖
    let A := |2 * f.A p (N₀ Z) (L E)|
    have hσ : 0 ≤ σ := Real.sqrt_nonneg _
    have hσ_sq : σ^2 = q.J p := Real.sq_sqrt (hρ.le.trans hρJ)
    have hj : 0 < f.J p := hρ.trans_le hρJ
    have hdual : σ*A ≤ a₀*τ*‖E‖ :=
      lower_nonJ_test_from_time_mass G W t d₀ g x E hΩ hs htilt hd hmult hj
    have hw : u*(σ*‖Y‖) ≤ C*S :=
      lower_spatial_source_weak q e F x α N hm hmin hJ he he₁ heq hN.le hz hr hb
    have hB : u * (σ*‖E‖) ≤ B := by
      rw [hY]
      calc
        _ ≤ u*(σ*(‖f.M p‖ * ‖g x • Y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((f.M p).le_opNorm _) hσ) hu.le
        _ = ‖f.M p‖ * (|g x| * (u*(σ*‖Y‖))) := by rw [norm_smul,Real.norm_eq_abs]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw (abs_nonneg _)) (norm_nonneg _)).trans_eq
            (by unfold B; ring)
    apply (le_div_iff₀ hρ).mpr
    change u^2 * A * ρ ≤ _
    calc
      _ ≤ u^2 * A * σ^2 := mul_le_mul_of_nonneg_left (hρJ.trans_eq hσ_sq.symm)
        (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      _ = (u^2*σ) * (σ*A) := by ring
      _ ≤ (u^2*σ) * (a₀*τ*‖E‖) :=
        mul_le_mul_of_nonneg_left hdual (mul_nonneg (sq_nonneg _) hσ)
      _ = U * (u*(σ*‖E‖)) := by unfold U a₀ τ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB hU


private theorem spatial_native_pull_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (H : Point → Y) {R G : ℝ}
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hgt : D dt g x = 0) (hgb : D db g x = 0)
    (hG : |g x| ≤ G) (ha : ∀ i, |lowerClockSlope t g x i| ≤ G)
    (hH : DifferentiableAt ℝ H (affineClock t d₀ g x))
    (hR : ∀ j, ‖PressureEnergy.partialD j H (affineClock t d₀ g x)‖ ≤ R)
    (i : Index) :
    ‖step i (H ∘ affineClock t d₀ g) x‖ ≤ (1+G)*R := by
  let F := affineClock t d₀ g
  let a := lowerClockSlope t g x
  have hFt : HasD x dt F (g x • dt) := by
    simpa only [F,affineClock,add_zero] using
      (PressureRows.clockChange_time t dt g x hg ht hgt).add (HasD.const x dt d₀)
  have hFb : HasD x db F db := by
    simpa only [F,affineClock,hgb,mul_zero,zero_smul,add_zero] using
      (PressureRows.clockChange_side t dt g x db hg hb).add (HasD.const x db d₀)
  have hFi (k : Axis) : HasD x (dy k) F (dy k + a k • dt) := by
    simpa only [F,affineClock,a,lowerClockSlope,add_zero] using
      (PressureRows.clockChange_side t dt g x (dy k) hg (hy k)).add (HasD.const x (dy k) d₀)
  have hd (j : PressureEnergy.Dir) : ‖D (PressureEnergy.vec j) H (F x)‖ ≤ R := by
    have hd' := hR j
    rw [PressureEnergy.partial_eq hH] at hd'
    exact hd'
  have hR₀ := (norm_nonneg _).trans (hR .t)
  have hG₀ := (abs_nonneg _).trans hG
  have hside (k : Axis) : ‖step (sideIndex k) (H ∘ F) x‖ ≤ (1+G)*R := by
    have he : step (sideIndex k) (H ∘ F) x = D (dy k) H (F x) + a k • D dt H (F x) := by
      have hd' := ((HasD.eval hH (dy k + a k • dt)).comp (f := F) (hFi k)).value
      simpa only [D,map_add,map_smul] using hd'
    rw [he,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add (hd (.y k)) ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (ha k) (hd .t) (norm_nonneg _) hG₀
  cases i with
  | none =>
    have he : step none (H ∘ F) x = g x • D dt H (F x) := by
      have hd' := ((HasD.eval hH (g x • dt)).comp (f := F) hFt).value
      simpa only [D,map_smul] using hd'
    change ‖step none (H ∘ F) x‖ ≤ _
    rw [he,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hG.trans (le_add_of_nonneg_left zero_le_one)) (hd .t)
      (norm_nonneg _) (by positivity)
  | some j =>
    fin_cases j
    · have he : step normalIndex (H ∘ F) x = D db H (F x) :=
        ((HasD.eval hH db).comp (f := F) hFb).value
      change ‖step normalIndex (H ∘ F) x‖ ≤ _
      rw [he]
      exact (hd .a).trans (le_mul_of_one_le_left hR₀ (le_add_of_nonneg_right hG₀))
    · exact hside 0
    · exact hside 1

private theorem spatial_compact_derivatives (e : Eigen) {K : Set Q}
    (hKC : IsCompact K) (hreg : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ‖fderiv ℝ (operator e) z‖ ≤ B ∧
      ∀ k, ‖sideSlopeOp e k z‖ ≤ B ∧ ‖fderiv ℝ (sideSlopeOp e k) z‖ ≤ B := by
  let b := fun k z => ‖sideSlopeOp e k z‖ + ‖fderiv ℝ (sideSlopeOp e k) z‖
  let f := fun z => ‖fderiv ℝ (operator e) z‖ + ∑ k, b k z
  have hf : ContinuousOn f K := by
    intro z hz
    have hO := ((op_smooth (hreg z hz)).fderiv_right (m := ∞) (by simp)).continuousAt.norm
    have hB (k : Axis) : ContinuousAt (b k) z := by
      have h := sideSlopeOp_smooth e k z (hreg z hz)
      exact h.continuousAt.norm.add (h.fderiv_right (m := ∞) (by simp)).continuousAt.norm
    unfold f
    simp only [Fin.sum_univ_two]
    exact (hO.add ((hB 0).add (hB 1))).continuousWithinAt
  obtain ⟨B,hB⟩ := (hKC.image_of_continuousOn hf).bddAbove
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro z hz
  have h : f z ≤ max 0 B := (hB ⟨z,hz,rfl⟩).trans (le_max_right _ _)
  have hpos (k : Axis) : 0 ≤ b k z :=
    add_nonneg (norm_nonneg (sideSlopeOp e k z)) (norm_nonneg (fderiv ℝ (sideSlopeOp e k) z))
  refine ⟨(le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hpos k)).trans h,?_⟩
  intro k
  have hk : b k z ≤ max 0 B :=
    (Finset.single_le_sum (f := fun i => b i z) (fun i _ => hpos i) (Finset.mem_univ k)).trans
      ((le_add_of_nonneg_left (norm_nonneg (fderiv ℝ (operator e) z))).trans h)
  exact ⟨(le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (sideSlopeOp e k) z))).trans hk,
    (le_add_of_nonneg_left (norm_nonneg (sideSlopeOp e k z))).trans hk⟩

/-- On a compact normalized chart the constants just used follow from
the usual physical coefficient bounds, the first normalized derivatives,
and the spatial square-root bound for the spacing. The time derivative
of J only needs the physical amplitude bound. -/
theorem lower_spatial_bounds_on_compact (e : Eigen) {K : Set Q}
    (hKC : IsCompact K) (hreg : ∀ z ∈ K, (symbols e).RegularAt z)
    {A G U : ℝ} (hA : 1 ≤ A) (hG : 0 ≤ G) (hU : 0 ≤ U) :
    ∃ P : ℝ, 1 ≤ P ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
      (ε : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    0 < ε → ε ≤ 1 → q.J p ≤ 1 →
    t dt = 1 → t db = 0 → (∀ k : Axis, t (dy k) = 0) →
    DifferentiableAt ℝ g x → D dt g x = 0 → D db g x = 0 →
    0 < g x → |g x| ≤ G → (∀ k, |lowerClockSlope t g x k| ≤ G) →
    PressureWord.Smooth q p → ContDiffAt ℝ ∞ z x → zN x ∈ K →
    SmallChange.Bounds q p ε A →
    (∀ i, i ≠ none → |step i (q.J ∘ F) x| ≤ A*Real.sqrt (q.J p)) →
    (∀ i, ‖step i zN x‖ ≤ U) →
    LowerSpatialBounds q e F x ε P := by
  obtain ⟨B,hB,hbound⟩ := spatial_compact_derivatives e hKC hreg
  let T := (1+G)*A
  let P := T*A + T + B + B*U
  have hA₀ := zero_le_one.trans hA
  have hT : 0 ≤ T := by unfold T; positivity
  have hAT : A ≤ T := le_mul_of_one_le_left hA₀ (le_add_of_nonneg_right hG)
  have hP₁ : T*A + T ≤ P := by
    unfold P
    exact (le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right (mul_nonneg hB hU))
  have hTP : T ≤ P := (le_add_of_nonneg_left (mul_nonneg hT hA₀)).trans hP₁
  have hAP := hAT.trans hTP
  have hBP : B ≤ P := by unfold P; linarith only [mul_nonneg hT hA₀,hT,mul_nonneg hB hU]
  have hBU : B*U ≤ P := le_add_of_nonneg_left (by positivity)
  refine ⟨P,hA.trans hAP,?_⟩
  intro q t d₀ g x ε F p z zN he he₁ hJ ht hb hy hg hgt hgb hgpos hGx ha h hz hK hc hspace hlow
  have hF : DifferentiableAt ℝ F x := by
    unfold F affineClock PressureRows.clockChange
    exact (differentiableAt_id.add ((t.differentiableAt.mul
      (hg.sub_const 1)).smul (differentiableAt_const _))).add (differentiableAt_const _)
  have hpull {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (H : Point → Y) (hH : DifferentiableAt ℝ H p) {b : ℝ}
      (hH' : ∀ j, ‖PressureEnergy.partialD j H p‖ ≤ A*b) (i : Index) :
      ‖step i (H ∘ F) x‖ ≤ T*b :=
    (spatial_native_pull_bound t d₀ g x H ht hb hy hg hgt hgb hGx ha hH hH' i).trans_eq
      (by unfold T; ring)
  have hJ₀ : 0 < q.J p := h.valid.positive
  have hsqrt : Real.sqrt (q.J p) ≤ 1 := Real.sqrt_le_one.mpr hJ
  have hdJ (i : Index) :
      |step i (q.J ∘ F) x| ≤ T ∧ |step i (q.J ∘ F) x| ≤ P*(ε+Real.sqrt (q.J p)) := by
    by_cases hi : i = none
    · subst i
      have htime := lower_time_rate_of_count q t d₀ g x [none] (n := 1) (by simp)
        ht hg hgt hgpos h.valid hc
      have h₁ : |step none (q.J ∘ F) x| ≤ g x*ε*A := by
        change |D dt (q.J ∘ affineClock t d₀ g) x| ≤ _
        simpa using htime
      have h₂ : g x*ε*A ≤ T*ε := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (((le_abs_self _).trans hGx).trans (le_add_of_nonneg_left zero_le_one)) hA₀) he.le
      exact ⟨(h₁.trans h₂).trans (mul_le_of_le_one_right hT he₁),
        (h₁.trans h₂).trans (mul_le_mul hTP (le_add_of_nonneg_right (Real.sqrt_nonneg _))
          he.le (hT.trans hTP))⟩
    · exact ⟨(hspace i hi).trans ((mul_le_of_le_one_right hA₀ hsqrt).trans hAT),
        (hspace i hi).trans (mul_le_mul hAP (le_add_of_nonneg_left he.le)
          (Real.sqrt_nonneg _) (hT.trans hTP))⟩
  let σ := fun y => (c q y).σ
  have hσ : DifferentiableAt ℝ σ p := h.frame.drift.differentiableAt le_rfl
  have hdσ (i : Index) : |step i (σ ∘ F) x| ≤ T*ε := by
    rw [← Real.norm_eq_abs]
    exact hpull σ hσ (fun j => by rw [Real.norm_eq_abs]; exact hc.dSigma j) i
  have hshift (i : Index) : |step i (fun y => q.J (F y) * (c q (F y)).σ) x| ≤ P*ε := by
    have h₁ := HasD.eval ((h.valid.J_D dt).diff.comp x hF) (Cartesian.e i)
    have h₂ := HasD.eval (hσ.comp x hF) (Cartesian.e i)
    have hprod : step i (fun y => q.J (F y) * (c q (F y)).σ) x =
        step i (q.J ∘ F) x * σ p + q.J p * step i (σ ∘ F) x := (h₁.smul h₂).value
    rw [hprod]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hJ₀]
    calc
      _ ≤ T*(A*ε) + 1*(T*ε) := add_le_add
        (mul_le_mul (hdJ i).1 hc.sigma (abs_nonneg _) hT)
        (mul_le_mul hJ (hdσ i) (abs_nonneg _) zero_le_one)
      _ = (T*A + T)*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hP₁ he.le
  have hzn : DifferentiableAt ℝ zN x :=
    ((LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz).differentiableAt (by simp)
  have hcomp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (H : Q → Y) (hH : ContDiffAt ℝ ∞ H (zN x))
      (hB' : ‖fderiv ℝ H (zN x)‖ ≤ B) (i : Index) : ‖step i (H ∘ zN) x‖ ≤ P := by
    change ‖fderiv ℝ (H ∘ zN) x (Cartesian.e i)‖ ≤ _
    rw [fderiv_comp x (hH.differentiableAt (by simp)) hzn,ContinuousLinearMap.comp_apply]
    exact ((fderiv ℝ H (zN x)).le_opNorm _).trans
      ((mul_le_mul hB' (hlow i) (norm_nonneg _) hB).trans hBU)
  have hB' := hbound _ hK
  refine ⟨⟨hA.trans hAP,hc.M.trans hAP,fun k => (hc.D k).trans hAP,
    fun k => (hc.C k).trans hAP,hc.ell.trans (div_le_div_of_nonneg_right hAP he.le),
    hc.R.trans (mul_le_mul_of_nonneg_right hAP he.le)⟩,
    hshift,?_,?_,?_,fun i => (hdJ i).2,
    hcomp _ (op_smooth (hreg _ hK)) hB'.1,
    fun k => (hB'.2 k).1.trans hBP,
    fun i k => hcomp _ (sideSlopeOp_smooth e k _ (hreg _ hK)) (hB'.2 k).2 i⟩
  · intro i
    exact (hpull (fun y => (c q y).M) (h.frame.M.differentiableAt le_rfl)
      hc.dM i).trans (mul_le_mul_of_nonneg_right hTP he.le)
  · intro i k
    exact (hpull (fun y => (c q y).D k) ((h.frame.D k).differentiableAt le_rfl)
      (fun j => hc.dD j k) i).trans (mul_le_mul_of_nonneg_right hTP he.le)
  · intro i
    exact (hpull (fun y => (c q y).R) (h.frame.R.differentiableAt le_rfl)
      hc.dR i).trans (mul_le_mul_of_nonneg_right hTP (sq_nonneg ε))

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_clock_other_spatial
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_nonJ_spatial
#print axioms MHDFourCusp.MHD.PressureWord.Top.lower_spatial_bounds_on_compact

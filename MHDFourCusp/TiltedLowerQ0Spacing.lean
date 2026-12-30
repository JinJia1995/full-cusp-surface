import MHDFourCusp.TiltedLowerQ0
import MHDFourCusp.TiltedTimeRawActual
import MHDFourCusp.TiltedFrozenRoughNorm
import MHDFourCusp.EntranceOperator
import MHDFourCusp.EntranceInteriorRoughGeometry

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open Column (Coeff Dir)

/-- Projection by the moving coefficient cancels the pure spacing hit.
A fixed test sees exactly the change of the physical V column. -/
theorem time_explicitJ_fixedV (c : TimeCoeff) (J' : ℝ)
    (x : Dir (Fin 2) → TimeData) (i : Fin 2) (V₀ : State) :
    let u := StripNorm.rowError {c with J := J'} x
    let v := StripNorm.rowError c x
    (u.w i - v.w i) - (u.k i - v.k i) • V₀ =
      (u.k i - v.k i) • (c.V - V₀) := by
  dsimp only
  have h := time_explicitJ_rough_zero c J' x i
  change (StripNorm.rowError {c with J := J'} x).w i -
      (StripNorm.rowError {c with J := J'} x).k i • c.V =
        (StripNorm.rowError c x).w i - (StripNorm.rowError c x).k i • c.V at h
  have hw : (StripNorm.rowError {c with J := J'} x).w i -
      (StripNorm.rowError c x).w i =
      ((StripNorm.rowError {c with J := J'} x).k i -
        (StripNorm.rowError c x).k i) • c.V := by
    rw [sub_smul]
    calc
      _ = (((StripNorm.rowError {c with J := J'} x).w i -
          (StripNorm.rowError {c with J := J'} x).k i • c.V) -
          ((StripNorm.rowError c x).w i - (StripNorm.rowError c x).k i • c.V)) +
          ((StripNorm.rowError {c with J := J'} x).k i • c.V -
            (StripNorm.rowError c x).k i • c.V) := by abel
      _ = _ := by rw [h, sub_self, zero_add]
  rw [hw, smul_sub]

/-- The spacing difference in the scalar k row is affine, with its exact
original transverse derivative slot. -/
theorem time_explicitJ_k_difference (c : TimeCoeff) (J' : ℝ)
    (x : Dir (Fin 2) → TimeData) (i : Fin 2) :
    (StripNorm.rowError {c with J := J'} x).k i -
      (StripNorm.rowError c x).k i = (J' - c.J) * c.s (x (.y i)) := by
  simp only [StripNorm.rowError,Coeff.D₀,Coeff.along,Coeff.s,Coeff.C_apply]
  ring

theorem time_explicitJ_fixedV_scale (c : TimeCoeff) (J' : ℝ)
    (x : Dir (Fin 2) → TimeData) (i : Fin 2) (V₀ : State) :
    let u := StripNorm.rowError {c with J := J'} x
    let v := StripNorm.rowError c x
    ‖(u.w i - v.w i) - (u.k i - v.k i) • V₀‖ =
      |J' - c.J| * |c.s (x (.y i))| * ‖c.V - V₀‖ := by
  dsimp only
  rw [time_explicitJ_fixedV, time_explicitJ_k_difference, norm_smul, Real.norm_eq_abs, abs_mul]

/-- In the matched physical projection the entire ordinary row is a
frozen transport of Y and a transverse derivative of the state block.
Every geometry derivative is inside Y; the explicit J terms cancel. -/
theorem ordinary_native_Y (c : TimeCoeff) (X : Dir (Fin 2) → TimeData) (i : Fin 2) :
    c.ehat (StripNorm.rowError c X) i =
      c.along (fun j => c.Y (X j) i) +
      (∑ j, c.D j (c.Y (X (.y j)) i)) +
      c.M (X (.y i)).v + c.s (X (.y i)) • c.R := by
  simp only [Coeff.ehat, StripNorm.rowError, Coeff.Y, Coeff.along, Coeff.D₀,
    Coeff.C_apply, Fin.sum_univ_two, smul_eq_mul, map_smul, map_sub,
    sub_smul, add_smul, smul_add, smul_sub, smul_smul]
  module

/-- Matched projection on the actual time mask. The two summands
are precisely the clock-pulled Y transport and a tilted transverse state row. -/
theorem ordinary_time_Y (c : TimeCoeff) (a : Fin 2 → ℝ) (w : TimeData) (i : Fin 2) :
    c.ehat (StripNorm.rowError c (clockInput a w)) i =
      c.Y w i - clockD c a (c.Y w i) - a i • (c.M w.v + c.s w • c.R) := by
  have hY (r : ℝ) : c.Y (clockScale r w) i = r • c.Y w i := by
    simp only [Coeff.Y, clockScale, smul_sub, smul_smul]
  rw [ordinary_native_Y]
  simp only [Coeff.along, clockInput]
  simp only [hY, s_clockScale]
  simp only [clockScale, zero_smul, smul_zero, add_zero, clockD,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_smul,
    Fin.sum_univ_two, ContinuousLinearMap.add_apply, neg_mul, neg_smul, smul_neg, smul_add,
    map_neg, smul_smul]
  module

open PressureRows (Eigen)

/-- A full, divided time column has the same physical derivative array as
the fine time column. Extraction happens before testing. -/
theorem actual_time_rough_input (e : Eigen) (z : Q) (g : ℝ)
    (a : Fin 2 → ℝ) (w : Q) :
    tiltedColumn e z g a (Pi.single none w) (fun i => Pi.single (sideIndex i) w) =
      g⁻¹ • assemble (StripNorm.rowError ((symbols e).coeff z)
        (clockInput a (StripNorm.column w))) := by
  have h : tiltedColumn e z g a (Pi.single none w) (fun i => Pi.single (sideIndex i) w) =
      g⁻¹ • operator e z (clockGrad a w) := by
    simp only [tiltedColumn, clockGrad, map_sub, map_sum, map_smul]
  rw [h, operator_apply]
  simp only [clockGrad_column]

/-- In the ordinary q₀ input, the fixed physical test kills the actual
pure spacing time column. There is no corresponding claim for the fine rows. -/
theorem actual_time_rough_spacing (e : Eigen) (z : Q) (g : ℝ)
    (a : Fin 2 → ℝ) (w : Q) (J' : ℝ) (c₀ : SmallFrozen.Coeff) :
    let c := (symbols e).coeff z
    let X := clockInput a (StripNorm.column w)
    let B := fun J => tiltedColumn e (atSpacing z J) g a
      (Pi.single none w) (fun i => Pi.single (sideIndex i) w)
    frozenRoughCLM c₀ (B J' - B c.J) =
      (g⁻¹ * (J' - c.J)) •
        ((∑ i, c₀.C i (c.s (X (.y i)) • (c.V - c₀.V))),
          fun i => c.s (X (.y i)) • (c.V - c₀.V)) := by
  intro c X B
  have hb (J : ℝ) : B J = g⁻¹ • assemble (StripNorm.rowError {c with J := J} X) := by
    simp only [B, actual_time_rough_input, coeff_atSpacing, c, X]
  have hbase : ({c with J := c.J} : TimeCoeff) = c := by cases c <;> rfl
  rw [hb, hb, hbase, ← smul_sub, map_smul, map_sub,
    frozenRoughCLM_apply, frozenRoughCLM_apply, ← smul_smul g⁻¹ (J' - c.J)]
  have hd (i : Fin 2) : c₀.ehat (StripNorm.rowError {c with J := J'} X) i -
      c₀.ehat (StripNorm.rowError c X) i =
      (J' - c.J) • (c.s (X (.y i)) • (c.V - c₀.V)) := by
    rw [← mul_smul]
    have he := time_explicitJ_fixedV c J' X i c₀.V
    dsimp only at he
    have hlin : c₀.ehat (StripNorm.rowError {c with J := J'} X) i -
        c₀.ehat (StripNorm.rowError c X) i =
        ((StripNorm.rowError {c with J := J'} X).w i -
          (StripNorm.rowError c X).w i) -
        ((StripNorm.rowError {c with J := J'} X).k i -
          (StripNorm.rowError c X).k i) • c₀.V := by
      simp only [Coeff.ehat, sub_smul]
      abel
    exact hlin.trans (he.trans (by rw [time_explicitJ_k_difference]))
  apply congrArg (fun y : TestBlock => g⁻¹ • y)
  apply Prod.ext
  · simp only [frozenRoughTest, extract_assemble, Prod.fst_sub, Prod.smul_fst,
      ← Finset.sum_sub_distrib, ← map_sub, hd, map_smul, Finset.smul_sum]
  · funext i
    exact hd i

theorem actual_time_rough_spacing_center (e : Eigen) (z : Q) (g : ℝ)
    (a : Fin 2 → ℝ) (w : Q) (J' : ℝ) :
    let c := (symbols e).coeff z
    let B := fun J => tiltedColumn e (atSpacing z J) g a
      (Pi.single none w) (fun i => Pi.single (sideIndex i) w)
    frozenRoughCLM c (B J' - B c.J) = 0 := by
  intro c B
  rw [actual_time_rough_spacing]
  have hz : (fun _ : Fin 2 => (0 : State)) = 0 := rfl
  simp [c, hz]

open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open Filter Topology
open scoped ContDiff

def ordinaryQ0CLM (c : SmallFrozen.Coeff) : Rows →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ State PressureRows.Bundle).comp (frozenRoughCLM c)

theorem ordinaryQ0CLM_apply (c : SmallFrozen.Coeff) (r : Rows) :
    ordinaryQ0CLM c r = ∑ i, c.C i (c.ehat (extract r) i) := by
  change (frozenRoughCLM c r).1 = _
  rw [frozenRoughCLM_apply] <;> rfl

/-- Restoring the sole lapse removes the inverse lapse in the physical
spacing increment. The mixed coefficient is paid by the V difference. -/
theorem actual_time_ordinary_spacing_norm (e : Eigen) (z : Q) (g : ℝ) (hg : g ≠ 0)
    (a : Fin 2 → ℝ) (w : Q) (J' : ℝ) (c₀ : SmallFrozen.Coeff) :
    let c := (symbols e).coeff z
    let X := clockInput a (StripNorm.column w)
    let B := fun J => tiltedColumn e (atSpacing z J) g a
      (Pi.single none w) (fun i => Pi.single (sideIndex i) w)
    ‖g • ordinaryQ0CLM c₀ (B J' - B c.J)‖ ≤
      |J' - c.J| * ((∑ i, ‖c₀.C i‖ * |c.s (X (.y i))|) * ‖c.V - c₀.V‖) := by
  intro c X B
  have h := congrArg Prod.fst (actual_time_rough_spacing e z g a w J' c₀)
  change ordinaryQ0CLM c₀ (B J' - B c.J) =
    (g⁻¹ * (J' - c.J)) • (∑ i, c₀.C i (c.s (X (.y i)) • (c.V - c₀.V))) at h
  rw [h, smul_smul, show g * (g⁻¹ * (J' - c.J)) = J' - c.J by
    rw [← mul_assoc, mul_inv_cancel₀ hg, one_mul], norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact ((c₀.C i).le_opNorm _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, mul_assoc])

def ordinaryTimeAt (e : Eigen) (c₀ : SmallFrozen.Coeff) (z : Q)
    (g : ℝ) (a : Fin 2 → ℝ) (w : Q) : State :=
  ordinaryQ0CLM c₀ (tiltedColumn e z g a (Pi.single none w)
    (fun i => Pi.single (sideIndex i) w))

/-- The same-cut value after restoring the single lapse. No spacing
coefficient is left in this ordinary time input. -/
theorem ordinaryTimeAt_matched (e : Eigen) (z : Q) (g : ℝ) (hg : g ≠ 0)
    (a : Fin 2 → ℝ) (w : Q) :
    let c := (symbols e).coeff z
    let H := StripNorm.column w
    g • ordinaryTimeAt e c z g a w =
      ∑ i, c.C i (c.Y H i - clockD c a (c.Y H i) -
        a i • (c.M H.v + c.s H • c.R)) := by
  intro c H
  rw [ordinaryTimeAt, actual_time_rough_input, map_smul, smul_smul, mul_inv_cancel₀ hg, one_smul,
    ordinaryQ0CLM_apply, extract_assemble]
  change (∑ i, c.C i (c.ehat (StripNorm.rowError c (clockInput a H)) i)) = _
  simp only [ordinary_time_Y]

def ordinaryTimeVMap (c₀ c : TimeCoeff) (X : Dir (Fin 2) → TimeData) :
    State →L[ℝ] State := ∑ i, c.s (X (.y i)) • c₀.C i

theorem ordinaryTimeAt_spacing (e : Eigen) (z : Q) (g : ℝ)
    (a : Fin 2 → ℝ) (w : Q) (c₀ : SmallFrozen.Coeff) :
    let c := (symbols e).coeff z
    let X := clockInput a (StripNorm.column w)
    ordinaryTimeAt e c₀ z g a w =
      ordinaryTimeAt e c₀ (atSpacing z 0) g a w +
        (g⁻¹ * c.J) • ordinaryTimeVMap c₀ c X (c.V - c₀.V) := by
  intro c X
  have hz : atSpacing z c.J = z := by
    rcases z with ⟨u,⟨j,k⟩,v,w'⟩
    rfl
  have h := congrArg Prod.fst (actual_time_rough_spacing e z g a w 0 c₀)
  simp only [hz, map_sub, Prod.smul_fst, Prod.fst_sub, zero_sub] at h
  change ordinaryTimeAt e c₀ (atSpacing z 0) g a w -
    ordinaryTimeAt e c₀ z g a w = _ at h
  simp only [ordinaryTimeVMap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    map_smul, mul_neg, neg_smul] at h ⊢
  calc
    _ = ordinaryTimeAt e c₀ (atSpacing z 0) g a w -
      (ordinaryTimeAt e c₀ (atSpacing z 0) g a w - ordinaryTimeAt e c₀ z g a w) := by abel
    _ = _ := by rw [h, sub_neg_eq_add]

/-- Differentiate the actual divided column with the test held at the
center. Only the physical V derivative survives from the spacing slope;
differentiating the lapse, the spacing, and the array within this factor
all multiply V(s)-V(s) and hence vanish. -/
theorem ordinary_time_deriv_at_center
    (e : Eigen) (z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ) (w : Q)
    {s dk : ℝ} {dA : State →L[ℝ] State} {dV dB : State}
    (hK : HasDerivAt (fun r => (g r)⁻¹ * ((symbols e).coeff (z r)).J) dk s)
    (hV : HasDerivAt (fun r => ((symbols e).coeff (z r)).V) dV s)
    (hA : HasDerivAt (fun r => ordinaryTimeVMap ((symbols e).coeff (z s))
        ((symbols e).coeff (z r)) (clockInput (a r) (StripNorm.column w))) dA s)
    (hB : HasDerivAt (fun r => ordinaryTimeAt e ((symbols e).coeff (z s))
        (atSpacing (z r) 0) (g r) (a r) w) dB s) :
    let c₀ := (symbols e).coeff (z s)
    HasDerivAt (fun r => ordinaryTimeAt e c₀ (z r) (g r) (a r) w)
      (dB + ((g s)⁻¹ * c₀.J) • ordinaryTimeVMap c₀ c₀ (clockInput (a s) (StripNorm.column w)) dV) s := by
  intro c₀
  have hV' := hV.sub_const c₀.V
  have hProd := hA.clm_apply hV'
  have h := hB.add (hK.smul hProd)
  simp only [show ((symbols e).coeff (z s)).V = c₀.V from rfl, sub_self, map_zero,
    zero_add, add_zero, smul_zero] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  exact ordinaryTimeAt_spacing e (z r) (g r) (a r) w c₀

/-- The divided time mask is the one in the actual pulled-back MHD operator,
not a separate frozen model. The base-point physical test can remain fixed
while the evaluation point moves. -/
theorem entrance_ordinary_time_value (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (y : Point) (w : Q) (c₀ : SmallFrozen.Coeff) :
    ordinaryQ0CLM c₀ (entrancePressureOperator q t d₀ g y (Pi.single none w)) =
      ordinaryTimeAt q.e c₀ (state q (affineClock t d₀ g y)) (g y)
        (fun i => t y * D (dy i) g y) w := by
  have hspace : spatialMask (Pi.single none w) = 0 := by
    funext j
    by_cases hj : j = none
    · simp [spatialMask, hj]
    · simp [spatialMask, Pi.single_apply, hj]
  simp only [entrancePressureOperator, ContinuousLinearMap.comp_apply,
    physicalTiltedArrayCLM_apply, ← exactTiltedEval_eq, exactTiltedEval, hspace,
    map_zero, zero_add, timeMask, sideMask, Pi.single_eq_same, ordinaryTimeAt] <;> rfl

/-- The ordinary q₀ part in the lower balance is the projected actual
pressure commutator, with four signed sources and only the outer lapse.
In particular the curl correction is not part of this operator. -/
theorem entrance_lower_q₀_ordinary_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hP : ContDiffAt ℝ ∞ (entrancePressureOperator q t d₀ g) x)
    (hF : (fun z => entrancePressureOperator q t d₀ g z
        (gradient (state q ∘ affineClock t d₀ g) z)) =ᶠ[𝓝 x]
      forcing q.e ∘ (state q ∘ affineClock t d₀ g))
    (hα : 2 ≤ α.length) :
    let F := affineClock t d₀ g
    let p := F x
    let u := state q ∘ F
    let H := Top.entranceWordColumn q t d₀ g α
    let P := entrancePressureOperator q t d₀ g
    let X := PressureEnergy.Graph.diff H p
    let c := Top.c q p
    let E := ordinaryQ0CLM c
    g x • (∑ i, c.C i (c.ehat (Top.lowerNativeRows c X) i)) =
      E (g x • (jet α (forcing q.e ∘ u) x - jet α P x (gradient u x))) -
      E (g x • (α.count none • step none P x (Pi.single none (jet α u x)))) -
      E (g x • clockOther α P u x) -
      E (g x • interior 2 α P (gradient u) x) := by
  intro F p u H P X c E
  have hr := entrance_commuted_rows q t d₀ g x α ht hb hy hg h0 hgb hInv hL hq hP hF hα
  change StripNorm.rowError c X = _ at hr
  change g x • (∑ i, c.C i (c.ehat (StripNorm.rowError c X) i)) = _
  rw [hr, ← ordinaryQ0CLM_apply]
  change g x • E _ = _
  simp only [map_smul, map_sub, smul_sub, F, u, P]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Eigen Chart D Axis dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The ordinary q₀ interior source uses the same normalized homogeneous
interior estimate as the highest-order balance. We need only its first
tested output, with sqrt J retained before using the lower time mass. -/
theorem entrance_lower_q₀_ordinary_interior
    (e : Eigen) (N : ℕ) (U : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε G Γ : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    zN x ∈ K → α.length ≤ N → 1 ≤ power α →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    PressureWord.Smooth q p →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    0 ≤ Γ →
    (∀ (ν : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) ν)) x‖ ≤ Γ) →
    |g x| ≤ G →
    let P := entrancePressureOperator q t d₀ g
    let R := -(g x • interior 2 α P (gradient z) x)
    let c₁ := (symbols e).coeff (zN x)
    let S := pulledScaledSize q F ε N m x
    m ^ (power α-3/5) * (Real.sqrt (q.J p) * ‖ordinaryQ0CLM (c q p) R‖) ≤
      G * ‖ordinaryQ0CLM c₁‖ * Γ * C₀ * S := by
  obtain ⟨C₀,hC₀,hbound⟩ := entrance_interior_homogeneous_source (G₀ := State) e N U hKC hU hrK
  refine ⟨C₀,hC₀,?_⟩
  intro q t d₀ g x α m ε G Γ F p z zN a hm hmin hJ he he₁ heq hnK
    hN hp hi h hs hg ha hr hLow hΓ hClock hG P R c₁ S
  have hεz : SmallFrozen.scaleQ ε (zN x) = z x := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
    rcases z x with ⟨w,k,v⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c q p = SmallFrozen.scaleCoeff ε c₁ := by
    have hb := SmallFrozen.coeff_scale he.ne' hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) =
      SmallFrozen.scaleCoeff ε c₁ at hb
    rw [hεz,← heq] at hb
    exact hb
  have hGeom (r : Rows) : ordinaryQ0CLM (c q p) (scaleRows ε 1 r) =
      ε • ordinaryQ0CLM c₁ r := by
    change (frozenRoughCLM (c q p) (scaleRows ε 1 r)).1 =
      ε • (frozenRoughCLM c₁ r).1
    rw [hc,roughScale_geometry] <;> rfl
  have hState (r : Rows) : ordinaryQ0CLM (c q p) (scaleRows 1 ε⁻¹ r) =
      ordinaryQ0CLM c₁ r := by
    change (frozenRoughCLM (c q p) (scaleRows 1 ε⁻¹ r)).1 =
      (frozenRoughCLM c₁ r).1
    rw [hc,roughScale_state c₁ ε he.ne']
  exact hbound q t d₀ g x α m ε G Γ _ _
    hm hmin hJ he he₁ heq hnK hN hp hi h hs hg ha hr hLow hΓ hClock hG hGeom hState


open PressureEnergy (Graph Col)

/-- Insert a separately paid source into the actual corrected lower current.
The source already includes the lapse; this estimate does not add another. -/
theorem entrance_lower_q₀_work_from_projected_norm (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (E : State) (m s B : ℝ) (hm : 0 < m) :
    let p := affineClock t d₀ g x
    let G := base q
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let r := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    q.Valid p →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ≤ f.J p →
    m ^ (power α - s) * (Real.sqrt (f.J p) * ‖E‖) ≤ B →
    (m ^ (power α)) ^ 2 * |2 * f.J p * f.A p (N₀ (G.Z W p)) (L E)| ≤
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * m ^ s * (m ^ (power α) * r) * B := by
  intro p G W f a L N₀ r hv hs ha hd hmult hmJ hB
  let u := m ^ (power α)
  let z := Real.sqrt ‖f.A p‖
  let b := Real.sqrt (f.J p) * ‖E‖
  let v := m ^ (power α - s)
  let k := m ^ s
  let Work := f.A p (N₀ (G.Z W p)) (L E)
  have hu : f.U p ∈ Ω := hv.ambient
  have hJ : 0 ≤ f.J p := hm.le.trans hmJ
  have h0 := lower_q₀_any_input_from_time_mass G W t d₀ g x E hu hs ha hd hmult hJ
  change |f.J p * Work| ≤ r * Real.sqrt (f.J p * f.A p E (L E)) at h0
  have hmetric := f.lower_sqrt_corrected_metric_from_norm p a hu hs ha L
    (fun w => (f.lowerClockMatrix_ringInverse p a hu hs ha w).2) hJ E
  change Real.sqrt (f.J p * f.A p E (L E)) ≤ (4/3:ℝ) * z * b at hmetric
  have hwork : |2 * f.J p * Work| ≤ 2 * (r * ((4/3:ℝ)*z*b)) := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left
      (h0.trans (mul_le_mul_of_nonneg_left hmetric (Real.sqrt_nonneg _))) (by norm_num)
  have huv : k * v = u := by
    unfold k v u
    rw [← Real.rpow_add hm]
    congr 1
    ring
  have hweight : u^2 = u*(k*v) := by rw [huv,pow_two]
  change v*b ≤ B at hB
  change u^2 * |2 * f.J p * Work| ≤ (8/3 : ℝ) * z * k * (u * r) * B
  have hu₀ : 0 ≤ u := (Real.rpow_pos_of_pos hm _).le
  have hk₀ : 0 ≤ k := (Real.rpow_pos_of_pos hm _).le
  have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  calc
    _ ≤ u^2 * (2 * (r * ((4/3:ℝ)*z*b))) := mul_le_mul_of_nonneg_left hwork (sq_nonneg u)
    _ = ((8/3:ℝ) * z*k*(u*r))*(v*b) := by rw [hweight]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

end MHDFourCusp.MHD.PressureWord.Top

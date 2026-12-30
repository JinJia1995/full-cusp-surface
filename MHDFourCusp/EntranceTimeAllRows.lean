import MHDFourCusp.TiltedGeometryTimeSingleton

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Column Filter Topology
open PressureRows (Chart Eigen D Axis dy)
open Divergence (dt)
open scoped ContDiff

theorem rowTime_affine (c : TimeCoeff) (X : PressureEnergy.Dir → TimeData) :
    assemble (StripNorm.rowError c X) =
      c.J • assemble (explicitJTimeRows c X) + assemble (StripNorm.rowError {c with J := 0} X) := by
  rw [explicitJTimeRows_raw_difference]
  cases c
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))) (Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))))
  all_goals
    simp only [assemble,StripNorm.rowError,Coeff.along,Coeff.D₀,Coeff.s,Coeff.C_apply,
      one_smul,zero_smul,smul_zero,add_zero,zero_add,sub_zero,one_mul,zero_mul,
      Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,Pi.smul_apply,Pi.add_apply]
  all_goals first | rfl | (simp only [smul_eq_mul]; ring) | (simp only [smul_add, smul_sub, add_smul]; module)

def actualTimeRows (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (w : Q) : Rows :=
  tiltedColumn e z g a (Pi.single none w) (fun i => Pi.single (sideIndex i) w)

theorem actual_time_rows_value (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (w : Q) :
    actualTimeRows e z g a w = g⁻¹ • assemble (StripNorm.rowError ((symbols e).coeff z)
      (clockInput a (StripNorm.column w))) := by
  have h : actualTimeRows e z g a w = g⁻¹ • operator e z (clockGrad a w) := by
    simp only [actualTimeRows, tiltedColumn, clockGrad, map_sub, map_sum, map_smul]
  rw [h,operator_apply]
  simp only [clockGrad_column]

def actualTimeRowsSlope (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (w : Q) : Rows :=
  g⁻¹ • assemble (explicitJTimeRows ((symbols e).coeff z) (clockInput a (StripNorm.column w)))

theorem actual_time_rows_affine (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (w : Q) :
    actualTimeRows e z g a w =
      z.2.1.1 • actualTimeRowsSlope e z g a w + actualTimeRows e (atSpacing z 0) g a w := by
  rw [actual_time_rows_value,rowTime_affine,smul_add,smul_comm g⁻¹]
  symm
  rw [actualTimeRowsSlope,actual_time_rows_value,coeff_atSpacing]
  rfl

theorem entrance_time_rows_value (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (w : Q) :
    entrancePressureOperator q t d₀ g x (Pi.single none w) =
      actualTimeRows q.e (state q (affineClock t d₀ g x)) (g x)
        (fun i => t x * D (dy i) g x) w := by
  have hspace : spatialMask (Pi.single none w) = 0 := by
    funext j
    by_cases hj : j = none <;> simp [spatialMask,hj,Pi.single_apply]
  simp only [entrancePressureOperator, ContinuousLinearMap.comp_apply,
    physicalTiltedArrayCLM_apply, ← exactTiltedEval_eq, exactTiltedEval, hspace,
    map_zero, zero_add, timeMask, sideMask, Pi.single_eq_same, actualTimeRows] <;> rfl

/-- The explicit J hit for the complete row vector of the actual
highest-order word. This is the source for both the state and geometric
balances, with the same scalar compression and the same remainder. -/
theorem entrance_all_time_rows_signed
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (ht : t dt = 1)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧
      g (PressureRows.clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let u := Top.entranceWordColumn q t d₀ g α (F x)
    let w := jet α z x
    let rest := q.J (F x) • step none (fun y => actualTimeRowsSlope q.e (z y) (g y) (a y) w) x +
      step none (fun y => actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w) x
    g x • (-(α.count none : ℝ) • step none (entrancePressureOperator q t d₀ g) x (Pi.single none w)) =
      (-(α.count none : ℝ) * D dt (q.J ∘ F) x) •
        assemble (explicitJTimeRows (Top.c q (F x)) (clockInput (a x) u)) +
      (-(α.count none : ℝ) * g x) • rest := by
  intro F z a u w rest
  let P := entrancePressureOperator q t d₀ g
  let qW :=  (Pi.single none w : Grad Q)
  let L := fun r : ℝ => x + r • Cartesian.e (none : Index)
  have hLt : HasDerivAt L (Cartesian.e (none : Index)) 0 := by
    simpa only [L,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (Cartesian.e (none : Index))).const_add x)
  have hL0 : L 0 = x := by simp [L]
  have along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Point → E) (hf : DifferentiableAt ℝ f x) :
      HasDerivAt (f ∘ L) (step none f x) 0 := by
    have hd : HasFDerivAt f (fderiv ℝ f x) (L 0) := by simpa only [hL0] using hf.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hLt
  have hgn := hInv.self_of_nhds.1
  have hp := entrance_pressure_operator_smooth q t d₀ g x h hq hg hgn ha
  have hs (J : ℝ) : ContDiffAt ℝ ∞ (fun y => actualTimeRows q.e (atSpacing (z y) J) (g y) (a y) w) x := by
    have hreg : (symbols q.e).RegularAt (atSpacing (z x) J) :=
      ⟨h.regular.R,h.regular.Λ,h.regular.M,h.regular.D⟩
    have hz : ContDiffAt ℝ ∞ (fun y => atSpacing (z y) J) x :=
      hq.fst.prodMk ((contDiffAt_const.prodMk hq.snd.fst.snd).prodMk hq.snd.snd)
    have hO := (op_smooth hreg).comp x hz
    have ht₀ := hO.clm_apply (contDiffAt_const (c := qW))
    have ht₁ (i : Axis) :=
      (ha i).smul (hO.clm_apply (contDiffAt_const (c := (Pi.single (sideIndex i) w : Grad Q))))
    exact (hg.inv hgn).smul (ht₀.sub (ContDiffAt.sum fun i _ => ht₁ i))
  have hSlope : ContDiffAt ℝ ∞ (fun y => actualTimeRowsSlope q.e (z y) (g y) (a y) w) x := by
    have hEq : (fun y => actualTimeRowsSlope q.e (z y) (g y) (a y) w) =
        fun y => actualTimeRows q.e (atSpacing (z y) 1) (g y) (a y) w -
          actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w := by
      funext y
      have h₁ := actual_time_rows_affine q.e (atSpacing (z y) 1) (g y) (a y) w
      change actualTimeRows q.e (atSpacing (z y) 1) (g y) (a y) w =
        (1 : ℝ) • actualTimeRowsSlope q.e (atSpacing (z y) 1) (g y) (a y) w +
          actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w at h₁
      have he : actualTimeRowsSlope q.e (atSpacing (z y) 1) (g y) (a y) w =
          actualTimeRowsSlope q.e (z y) (g y) (a y) w := by
        unfold actualTimeRowsSlope
        rw [coeff_atSpacing]
        rfl
      rw [h₁, one_smul, he, add_sub_cancel_right]
    rw [hEq]
    exact (hs 1).sub (hs 0)
  have hJ : DifferentiableAt ℝ (fun y => (z y).2.1.1) x :=
    hq.snd.fst.fst.differentiableAt (by simp)
  have hRaw := (((along _ hJ).smul (along _ (hSlope.differentiableAt (by simp)))).add
    (along _ ((hs 0).differentiableAt (by simp))))
  have hAff : (fun r => actualTimeRows q.e (z (L r)) (g (L r)) (a (L r)) w) =ᶠ[𝓝 (0:ℝ)]
      (fun r => (z (L r)).2.1.1 • actualTimeRowsSlope q.e (z (L r)) (g (L r)) (a (L r)) w +
        actualTimeRows q.e (atSpacing (z (L r)) 0) (g (L r)) (a (L r)) w) :=
    Eventually.of_forall fun r => actual_time_rows_affine q.e (z (L r)) (g (L r)) (a (L r)) w
  have hr := hRaw.congr_of_eventuallyEq hAff
  let ev := ContinuousLinearMap.apply ℝ Rows qW
  have hE := ev.hasFDerivAt.comp_hasDerivAt 0 (along P (hp.differentiableAt (by simp)))
  have hh := hE.congr_of_eventuallyEq (Eventually.of_forall
    fun r => (entrance_time_rows_value q t d₀ g (L r) w).symm)
  have hEq := hh.unique hr
  simp only [Function.comp_apply,hL0] at hEq
  change g x • (-(α.count none : ℝ) • ev (step none P x)) = _
  rw [hEq, add_assoc]
  have hcol : u = StripNorm.column w := Top.entranceWordColumn_at q t d₀ g α x ht hInv
  rw [hcol]
  simp only [actualTimeRowsSlope,rest,smul_add,smul_smul]
  have hscalar : g x * (-(α.count none : ℝ) * (D dt (q.J ∘ F) x * (g x)⁻¹)) =
      -(α.count none : ℝ) * D dt (q.J ∘ F) x := by
    field_simp [hgn] <;> ring
  have hD : step none (fun y => (z y).2.1.1) x = D dt (q.J ∘ F) x := rfl
  have hj0 : (z x).2.1.1 = q.J (F x) := rfl
  have hc : (symbols q.e).coeff (z x) = Top.c q (F x) := rfl
  rw [hD,hscalar,hj0,hc]
  have h₀ : g x * (-(α.count none : ℝ)) = (-(α.count none : ℝ)) * g x := by ring
  have h₁ : g x * (-(α.count none : ℝ) * q.J (F x)) =
      (-(α.count none : ℝ)) * g x * q.J (F x) := by ring
  rw [h₁,h₀]
  ac_rfl

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_all_time_rows_signed

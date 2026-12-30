import MHDFourCusp.TiltedLowerJoint

/-! Changing only the longitudinal component preserves the time mass
and introduces precisely one extra cutoff edge. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy
open Cusp MeasureTheory Set Topology Filter
open scoped ContDiff

def correctedNormal (F : Flux) (h : Point → ℝ) : Flux
  | .a => fun x => F .a x - h x
  | j => F j

theorem correctedNormal_regular {b : Box} {F : Flux} {h : Point → ℝ}
    (hF : b.RegularFlux F) (hh : b.On (fun x => ContDiffAt ℝ 1 h x)) :
    b.RegularFlux (correctedNormal F h) := by
  constructor
  · intro t ht z hz j
    cases j with
    | t => exact hF.smooth t ht z hz .t
    | a => exact (hF.smooth t ht z hz .a).sub (hh t ht z hz)
    | y i => exact hF.smooth t ht z hz (.y i)
  · exact hF.periodic

theorem correctedNormal_div {F : Flux} {h : Point → ℝ} {x : Point}
    (hF : DifferentiableAt ℝ (F .a) x) (hh : DifferentiableAt ℝ h x) :
    totalDiv (correctedNormal F h) x = totalDiv F x - diagonal (fun _ => h) .a x := by
  have hd : diagonal (correctedNormal F h) .a x =
      diagonal F .a x - diagonal (fun _ => h) .a x := by
    simp only [diagonal, correctedNormal, fderiv_sub hF hh, ContinuousLinearMap.sub_apply]
  unfold totalDiv spaceDiv
  rw [hd]
  change diagonal F .t x + (_ + ∑ i, diagonal F (.y i) x) =
    diagonal F .t x + (_ + ∑ i, diagonal F (.y i) x) - _
  ring

theorem correctedNormal_edge {b : Box} {F : Flux} {h : Point → ℝ}
    (hF : b.RegularFlux F) (hh : b.On (fun x => ContDiffAt ℝ 1 h x)) :
    b.edge (correctedNormal F h) = b.edge F - b.edge (fun _ => h) := by
  have hz : b.RegularFlux (fun j => correctedNormal (fun _ => fun _ => 0) (fun x => -h x) j) :=
    correctedNormal_regular
      ⟨fun _ _ _ _ _ => contDiffAt_const, fun _ _ => rfl⟩
      (fun t ht z hz => (hh t ht z hz).neg)
  have hr : b.Joint h := Box.Joint.of_at fun t ht z hz => (hh t ht z hz).continuousAt
  have he (t : ℝ) (ht : t ∈ Icc b.start b.stop) :
      b.collar (correctedNormal F h) t = b.collar F t - b.collar (fun _ => h) t := by
    unfold Box.collar
    simp only [correctedNormal, mul_sub]
    exact integral_sub
      (b.slope_cont.continuousOn.mul ((hF.joint .a).slice ht)).integrableOn_Icc
      (b.slope_cont.continuousOn.mul (hr.slice ht)).integrableOn_Icc
  have hcont : ContinuousOn (b.collar (fun _ => h)) (Icc b.start b.stop) := by
    apply hz.collar_cont.congr
    intro t _
    simp [Box.collar, correctedNormal]
  have hi (f : ℝ → ℝ) (hc : ContinuousOn f (Icc b.start b.stop)) :
      IntervalIntegrable f volume b.start b.stop := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le b.time]
  unfold Box.edge
  rw [← intervalIntegral.integral_sub (hi _ hF.collar_cont) (hi _ hcont)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le b.time]
  exact he

/-- A differentiated longitudinal scalar moves its principal derivative
off the source and puts its cutoff-derivative term into the old damping. -/
theorem correctedNormal_signed {b : Box} {F : Flux}
    {h damp extra source principal residual : Point → ℝ}
    (hF : b.RegularFlux F) (hh : b.On (fun x => ContDiffAt ℝ 1 h x))
    (hdamp : b.Joint (fun x => damp x + extra x))
    (hold : b.On (fun x => totalDiv F x + damp x = source x + principal x))
    (hder : b.On (fun x => diagonal (fun _ => h) .a x = principal x + extra x + residual x)) :
    b.mass (F .t) b.stop + b.volume (fun x => damp x + extra x) =
      b.mass (F .t) b.start + b.volume (fun x => source x - residual x) +
        (b.edge F - b.edge (fun _ => h)) := by
  have hreg := correctedNormal_regular hF hh
  have hbal : b.On (fun x => totalDiv (correctedNormal F h) x + (damp x + extra x) =
      source x - residual x) := by
    intro t ht z hz
    let x := event t z
    change totalDiv (correctedNormal F h) x + (damp x + extra x) = source x - residual x
    rw [correctedNormal_div ((hF.smooth t ht z hz .a).differentiableAt le_rfl)
      ((hh t ht z hz).differentiableAt le_rfl), hder t ht z hz]
    linarith only [hold t ht z hz]
  have hb := hreg.signed hdamp hbal
  rw [correctedNormal_edge hF hh] at hb
  exact hb


theorem Box.slope_supported_on_collar (b : Box) {z : Space} (hz : z ∈ Set.Icc b.lo b.hi)
    (hχ : ∀ r ∈ Set.Icc (b.lo 0) (b.hi 0), b.χ r ^ 2 ≤ 1) (hn : b.slope z ≠ 0) :
    b.weight z < 1 := by
  have hzl : b.lo 0 ≤ z 0 := hz.1 0
  have hzh : z 0 ≤ b.hi 0 := hz.2 0
  have hl : b.lo 0 < z 0 := lt_of_le_of_ne hzl (fun he => hn (by simp [Box.slope, ← he, b.left]))
  have hr : z 0 < b.hi 0 := lt_of_le_of_ne hzh (fun he => hn (by simp [Box.slope, he, b.right]))
  by_contra h
  have hev : (fun r : ℝ => b.χ r ^ 2) (z 0) = 1 :=
    le_antisymm (hχ _ ⟨hzl,hzh⟩) (le_of_not_gt h)
  have hm : IsMaxOn (fun r : ℝ => b.χ r ^ 2) (Icc (b.lo 0) (b.hi 0)) (z 0) := by
    apply Filter.eventually_principal.mpr
    intro r hr'
    exact (hχ r hr').trans_eq hev.symm
  have he := (hm.isLocalMax (Icc_mem_nhds hl hr)).deriv_eq_zero
  have hd := ((b.smooth.differentiable le_rfl (z 0)).hasDerivAt.pow 2).deriv
  apply hn
  unfold Box.slope
  rw [he] at hd
  simp at hd
  rcases hd with hc | hc <;> simp [hc]

namespace Fields

theorem lowerClockInverse_upper (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω)
    (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) (L : Mat)
    (hL : ∀ z, f.lowerClockMatrix p a (L z) = z) (z : State) :
    f.A p z (L z) ≤ (16/9 : ℝ) * f.A p z z := by
  let r : ℝ := 9/16
  have h := f.lowerClockMatrix_coercive p a hu hs ha (L z)
  rw [hL] at h
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ r by norm_num [r])
  have hp := ConeSpeed.metric_nonneg hu (z - r • L z)
  have hsym : f.A p (L z) z = f.A p z (L z) := metric_comm _ _ _
  change 0 ≤ f.A p (z - r • L z) (z - r • L z) at hp
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hsym] at hp
  norm_num [r] at he hp
  linarith only [he,hp]

theorem lowerSide_inverse_diagonal_abs (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω)
    (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) (L : Mat)
    (hL : ∀ z, f.lowerClockMatrix p a (L z) = z) (z : State) :
    |f.A p z (f.lowerSideMatrix p a (L z))| ≤ (7/9 : ℝ) * f.A p z z := by
  have hS : f.lowerSideMatrix p a (L z) = L z - z := by
    calc
      _ = L z - f.lowerClockMatrix p a (L z) := by
        simp only [Fields.lowerClockMatrix, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.id_apply, sub_sub_cancel]
      _ = L z - z := by rw [hL z]
  rw [hS, map_sub]
  have h₁ := f.lowerClockInverse_damping p a hu hs ha L hL z
  have h₂ := f.lowerClockInverse_upper p a hu hs ha L hL z
  have h₃ : 0 ≤ f.A p z z := ConeSpeed.metric_nonneg hu z
  exact abs_le.mpr ⟨by linarith only [h₁,h₃], by linarith only [h₂]⟩

end Fields
end MHDFourCusp.MHD.PressureEnergy
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology Set
open PressureEnergy
open PressureRows (Chart Axis D dy db HasD)
open Divergence (dt)

def lowerClockSlope (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (x : Point) :
    Axis → ℝ := fun i => t x * D (dy i) g x

def lowerFluxCorrection (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) : ℝ :=
  let p := affineClock t d₀ g x
  let f := G.fields
  let a := lowerClockSlope t g x
  let L := Ring.inverse (f.lowerClockMatrix p a)
  let V := f.M p (G.Z W p)
  g x * f.m p * f.A p V (f.lowerSideMatrix p a (L V))


def lowerCorrectionForm (G : Graph) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) : Cusp.LocalEnergy.Form State :=
  let p := affineClock t d₀ g x
  let a := lowerClockSlope t g x
  let f := G.fields
  let L := Ring.inverse (f.lowerClockMatrix p a)
  (f.A p).comp ((f.lowerSideMatrix p a).comp L)

theorem lowerCorrectionForm_smooth (G : Graph) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (hg : ContDiffAt ℝ 2 g x)
    (hG : G.FrameC1 (affineClock t d₀ g x))
    (hs : ∀ i : Axis, PressureEnergy.axis (G.fields.U (affineClock t d₀ g x)) i.succ ≤ 7/4)
    (ha : ∑ i, |lowerClockSlope t g x i| ≤ 1/4) :
    ContDiffAt ℝ 1 (lowerCorrectionForm G t d₀ g) x := by
  let F := affineClock t d₀ g
  let p := F x
  let f := G.fields
  let a := lowerClockSlope t g
  let S := fun y => f.lowerSideMatrix (F y) (a y)
  let K := fun y => f.lowerClockMatrix (F y) (a y)
  have hg₁ : ContDiffAt ℝ 1 g x := hg.of_le (by decide)
  have hF : ContDiffAt ℝ 1 F x := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiffAt_id.add ((t.contDiff.contDiffAt.mul (hg₁.sub contDiffAt_const)).smul
      contDiffAt_const)).add contDiffAt_const
  have hA : ContDiffAt ℝ 1 (f.A ∘ F) x := hG.A.comp x hF
  have ha₁ (i : Axis) : ContDiffAt ℝ 1 (fun y => a y i) x := by
    unfold a lowerClockSlope PressureRows.D
    exact t.contDiff.contDiffAt.mul
      ((hg.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)
  have hS : ContDiffAt ℝ 1 S x := by
    unfold S Fields.lowerSideMatrix
    exact ContDiffAt.sum fun i _ => (ha₁ i).smul ((hG.D i).comp x hF)
  have hK : ContDiffAt ℝ 1 K x := contDiffAt_const.sub hS
  obtain ⟨u,hu⟩ := f.lowerClockMatrix_isUnit p (a x) hG.state hs ha
  have hu' : (↑u : PressureEnergy.Mat) = K x := hu
  have hinv := (contDiffAt_ringInverse (𝕜 := ℝ) (n := (1 : WithTop ℕ∞)) u)
  rw [hu'] at hinv
  have hL : ContDiffAt ℝ 1 (Ring.inverse ∘ K) x := hinv.comp x hK
  exact hA.clm_comp (hS.clm_comp hL)

theorem lowerFluxCorrection_as_quadratic (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let V := f.M p (G.Z W p)
    lowerFluxCorrection G W t d₀ g x =
      g x * f.m p * lowerCorrectionForm G t d₀ g x V V := by
  intro p f V
  unfold lowerFluxCorrection lowerCorrectionForm
  simp only [ContinuousLinearMap.comp_apply, Fields.A]
  rw [metric_comm]


theorem lowerCorrectionForm_symmetric (G : Graph) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point)
    (hu : G.fields.U (affineClock t d₀ g x) ∈ Ω)
    (hs : ∀ i : Axis, PressureEnergy.axis (G.fields.U (affineClock t d₀ g x)) i.succ ≤ 7/4)
    (ha : ∑ i, |lowerClockSlope t g x i| ≤ 1/4) (v w : State) :
    lowerCorrectionForm G t d₀ g x v w = lowerCorrectionForm G t d₀ g x w v := by
  let p := affineClock t d₀ g x
  let f := G.fields
  let a := lowerClockSlope t g x
  let L := Ring.inverse (f.lowerClockMatrix p a)
  change f.A p (f.lowerSideMatrix p a (L v)) w = f.A p (f.lowerSideMatrix p a (L w)) v
  exact (f.lowerSide_inverse_adj p a L hu
    (fun z => (f.lowerClockMatrix_ringInverse p a hu hs ha z).2) v w).trans
      (metric_comm _ _ _)

theorem lowerFluxCorrection_derivative (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (hg : ContDiffAt ℝ 2 g x) (hG : G.FrameC1 (affineClock t d₀ g x))
    (hW : Graph.ColumnC1 W (affineClock t d₀ g x))
    (hs : ∀ i : Axis, PressureEnergy.axis (G.fields.U (affineClock t d₀ g x)) i.succ ≤ 7/4)
    (ha : ∑ i, |lowerClockSlope t g x i| ≤ 1/4) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let C := lowerCorrectionForm G t d₀ g
    let Z := G.Z W
    let V := f.M p (Z p)
    let U := D db (Z ∘ F) x
    let ell := fun y => g y * f.m (F y)
    diagonal (fun _ => lowerFluxCorrection G W t d₀ g) .a x =
      2 * ell x * C x V (f.M p U) + D db ell x * C x V V +
      ell x * (2 * C x V (D db (f.M ∘ F) x (Z p)) + D db C x V V) := by
  intro F p f C Z V U ell
  have hF : DifferentiableAt ℝ F x := by
    have hg' : DifferentiableAt ℝ g x := hg.differentiableAt (by decide)
    unfold F affineClock PressureRows.clockChange
    fun_prop
  have hC := (lowerCorrectionForm_smooth G t d₀ g x hg hG hs ha).differentiableAt le_rfl
  have hM : DifferentiableAt ℝ (f.M ∘ F) x := (hG.M.differentiableAt le_rfl).comp x hF
  have hZ : DifferentiableAt ℝ (Z ∘ F) x := ((hG.Z hW).differentiableAt le_rfl).comp x hF
  have hE : DifferentiableAt ℝ ell x :=
    (hg.differentiableAt (by decide)).mul ((hG.m.differentiableAt le_rfl).comp x hF)
  have hs' := lowerCorrectionForm_symmetric G t d₀ g x hG.state hs ha
  have hV := (HasD.eval hM db).apply (HasD.eval hZ db)
  have hq := ((HasD.eval hC db).apply hV).apply hV
  have h := ((HasD.eval hE db).smul hq).value
  change D db (fun y => ell y • C y (f.M (F y) (Z (F y))) (f.M (F y) (Z (F y)))) x = _ at h
  have he : lowerFluxCorrection G W t d₀ g =
      fun y => ell y • C y (f.M (F y) (Z (F y))) (f.M (F y) (Z (F y))) := by
    funext y
    exact lowerFluxCorrection_as_quadratic G W t d₀ g y
  change D db (lowerFluxCorrection G W t d₀ g) x = _
  rw [he, h]
  simp only [Function.comp_apply, map_add, ContinuousLinearMap.add_apply, smul_eq_mul]
  rw [show f.M (F x) (Z (F x)) = V from rfl]
  rw [hs' (D db (f.M ∘ F) x (Z p)) V, hs' (f.M p U) V]
  ring

/-- This is the particular principal term removed by the flux correction.
The identity uses the same actual column on both occurrences of the test. -/
theorem lower_actual_remaining_longitudinal_split (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hg0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (h : G.Smooth W (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let Z := G.Z W
    let V := f.M p (Z p)
    let c := G.c p
    let e := lowerCurlRows c (Graph.diff W p)
    let q := c.Q e (W p) (G.change p)
    let q₀ := c.Q₀ e (W p) (G.change p)
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let B := fun z => ∑ i, a i • f.D i p (L z)
    let Y := ∑ i : Axis, f.D i p (D (dy i) (Z ∘ F) x)
    let U := D db (Z ∘ F) x
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (G.q p).M (G.q p).R = 0 →
    (∀ i, (G.q p).M ((G.q p).RK i) = (G.q p).C i (G.q p).R) →
    lowerRemaining G W p =
      (2 * f.A p V
        (f.test p q + f.m p • (f.J p • Y -
          B (f.M p q + f.J p • q₀ - f.J p • (f.σ p • U + Y)))) +
      2 * f.J p * f.A p (f.test p (Z p)) q₀ +
      Cusp.TransportFlux.paired c (W p) (f.A p) (lowerActualYForce G W p) +
      G.errorY W p + G.lowerRegularCoefficient W p) +
      2 * f.m p * lowerCorrectionForm G t d₀ g x V (f.M p U) := by
  intro F p f Z V c e q q₀ a L B Y U hu hs ha hR hRi
  have hC : lowerCorrectionForm G t d₀ g x V (f.M p U) = f.A p V (B (f.M p U)) := by
    change f.A p (f.lowerSideMatrix p a (L V)) (f.M p U) = _
    have he := f.lowerSide_inverse_adj p a L hu
      (fun z => (f.lowerClockMatrix_ringInverse p a hu hs ha z).2) V (f.M p U)
    simpa only [B, Fields.lowerSideMatrix, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply] using he
  rw [hC]
  rw [lower_actual_remaining_without_cross_time G W t d₀ g x ht hb hy hg hg0 hgb hn h
    hu hs ha hR hRi]
  change
    2 * f.A p V (f.test p q +
      f.m p • (f.J p • Y - B (f.M p q + f.J p • q₀ - f.M p U - f.J p • (f.σ p • U + Y)))) +
      2 * f.J p * f.A p (f.test p (Z p)) q₀ +
      Cusp.TransportFlux.paired c (W p) (f.A p) (lowerActualYForce G W p) +
      G.errorY W p + G.lowerRegularCoefficient W p = _
  rw [show f.M p q + f.J p • q₀ - f.M p U - f.J p • (f.σ p • U + Y) =
    (f.M p q + f.J p • q₀ - f.J p • (f.σ p • U + Y)) - f.M p U by abel]
  have hsub (v w : State) : B (v - w) = B v - B w := by
    simp only [B, map_sub, smul_sub, Finset.sum_sub_distrib]
  rw [hsub]
  let T := B (f.M p q + f.J p • q₀ - f.J p • (f.σ p • U + Y))
  let H := B (f.M p U)
  have he : f.test p q + f.m p • (f.J p • Y - (T - H)) =
      (f.test p q + f.m p • (f.J p • Y - T)) + f.m p • H := by
    simp only [smul_sub]
    abel
  rw [he, map_add, map_smul, smul_eq_mul]
  ring


theorem lower_multiplier_label (G : Graph) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point)
    (hb : t db = 0) (hg : DifferentiableAt ℝ g x) (hgb : D db g x = 0)
    (hG : G.FrameC1 (affineClock t d₀ g x)) :
    D db (fun y => g y * G.fields.m (affineClock t d₀ g y)) x =
      g x * G.fields.m' (affineClock t d₀ g x) := by
  let p := affineClock t d₀ g x
  let f := G.fields
  have hF : HasD x db (affineClock t d₀ g) db := by
    simpa only [affineClock,hgb,mul_zero,zero_smul,add_zero] using
      (PressureRows.clockChange_side t dt g x db hg hb).add (HasD.const x db d₀)
  have hc : HasDerivAt (fun b => f.cut (p (some 0) + b)) (deriv f.cut (p (some 0))) 0 := by
    have hc' : DifferentiableAt ℝ f.cut (p (some 0)) := hG.cutoff.differentiableAt (by decide)
    simpa using hc'.hasDerivAt.comp_of_eq (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).const_add (p (some 0))) (by simp)
  have hm : HasD p db f.m (f.m' p) := by
    refine ⟨hG.m.differentiableAt le_rfl, ?_⟩
    change fderiv ℝ f.m p (vec .a) = _
    rw [← partial_eq (hG.m.differentiableAt le_rfl) .a]
    change partialD .a f.m p = f.m' p
    have hh := (hc.const_mul f.ν).deriv
    simpa only [partialD, Cusp.LocalEnergy.sliceDeriv, Fields.m, Fields.m', line, vec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cusp.Cartesian.e, Pi.single_eq_same, mul_one] using hh
  have hh := ((HasD.eval hg db).smul (hm.comp hF)).value
  simpa [hgb,smul_eq_mul] using hh

/-- Exact signed fixed-cut balance on the actual entrance word. The
coefficient residual retains the derivative of the inverse-clock form. -/
theorem entrance_lower_corrected_signed_balance
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (h : Smooth q (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let a := lowerClockSlope t g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    let Z := G.Z W
    let V := f.M p (Z p)
    let C := lowerCorrectionForm G t d₀ g
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let J := q.J ∘ F
    G.FrameC1 p → Graph.ColumnC1 W p →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    totalDiv (correctedNormal (affineLowerCurrent G W t d₀ g)
      (lowerFluxCorrection G W t d₀ g)) x +
      g x * (f.m' p * f.A p V (L V)) - D dt J x * lowerTiltedMass G W p a =
      g x * (f.σ p * D db J x * lowerSpacingMass G W p +
        ∑ i, D (dy i) J x * lowerSpacingSide G W p i) +
      g x * (lowerRemaining G W p - 2 * f.m p * C x V (f.M p (D db (Z ∘ F) x))) -
      g x * f.m p * (2 * C x V (D db (f.M ∘ F) x (Z p)) + D db C x V V) := by
  intro F p a G W f Z V C L J hG hW hs ha
  have hg' : DifferentiableAt ℝ g x := hg.differentiableAt (by decide)
  have hF : DifferentiableAt ℝ F x := by
    unfold F affineClock PressureRows.clockChange
    fun_prop
  have hC := (lowerCorrectionForm_smooth G t d₀ g x hg hG hs ha).differentiableAt le_rfl
  have hZp : DifferentiableAt ℝ Z (F x) := (hG.Z hW).differentiableAt le_rfl
  have hMp : DifferentiableAt ℝ f.M (F x) := hG.M.differentiableAt le_rfl
  have hV : DifferentiableAt ℝ (fun y => f.M (F y) (Z (F y))) x :=
    (hMp.comp x hF).clm_apply (hZp.comp x hF)
  have hq : lowerFluxCorrection G W t d₀ g =
      fun y => (g y * f.m (F y)) * C y (f.M (F y) (Z (F y))) (f.M (F y) (Z (F y))) := by
    funext y
    exact lowerFluxCorrection_as_quadratic G W t d₀ g y
  have hdiff : DifferentiableAt ℝ (lowerFluxCorrection G W t d₀ g) x := by
    rw [hq]
    exact (hg'.mul ((hG.m.differentiableAt le_rfl).comp x hF)).mul
      ((hC.clm_apply hV).clm_apply hV)
  have hOld : DifferentiableAt ℝ (G.current W .a) (F x) :=
    (hG.current hW .a).differentiableAt le_rfl
  have hFa : DifferentiableAt ℝ (affineLowerCurrent G W t d₀ g .a) x :=
    hg'.mul (hOld.comp x hF)
  have hmain := entrance_lower_signed_balance q t d₀ g cut ν x α ht hb hy hg h0 hgb h hG hW
  have hd := lowerFluxCorrection_derivative G W t d₀ g x hg hG hW hs ha
  dsimp only at hd
  rw [lower_multiplier_label G t d₀ g x hb hg' hgb hG] at hd
  have hn := (lower_flux_normal_square f p a L hG.state hs ha
    (fun z => (f.lowerClockMatrix_ringInverse p a hG.state hs ha z).2) V).1
  have hform : C x V V = f.A p V (f.lowerSideMatrix p a (L V)) :=
    metric_comm _ _ _
  rw [correctedNormal_div hFa hdiff, hd, ← hn, ← hform]
  change totalDiv (affineLowerCurrent G W t d₀ g) x +
      g x * (f.m' p * f.A p V V) - D dt J x * lowerTiltedMass G W p a =
      g x * (f.σ p * D db J x * lowerSpacingMass G W p +
        ∑ i, D (dy i) J x * lowerSpacingSide G W p i) + g x * lowerRemaining G W p at hmain
  linear_combination hmain


theorem lowerFluxCorrection_smooth (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (hg : ContDiffAt ℝ 2 g x) (hG : G.FrameC1 (affineClock t d₀ g x))
    (hW : Graph.ColumnC1 W (affineClock t d₀ g x))
    (hs : ∀ i : Axis, PressureEnergy.axis (G.fields.U (affineClock t d₀ g x)) i.succ ≤ 7/4)
    (ha : ∑ i, |lowerClockSlope t g x i| ≤ 1/4) :
    ContDiffAt ℝ 1 (lowerFluxCorrection G W t d₀ g) x := by
  let F := affineClock t d₀ g
  let p := F x
  let f := G.fields
  have hg' : ContDiffAt ℝ 1 g x := hg.of_le (by decide)
  have hF : ContDiffAt ℝ 1 F x := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiffAt_id.add ((t.contDiff.contDiffAt.mul (hg'.sub contDiffAt_const)).smul
      contDiffAt_const)).add contDiffAt_const
  have hV : ContDiffAt ℝ 1 (fun y => f.M (F y) (G.Z W (F y))) x :=
    ((hG.M.comp x hF).clm_apply ((hG.Z hW).comp x hF))
  have hC := lowerCorrectionForm_smooth G t d₀ g x hg hG hs ha
  have he : lowerFluxCorrection G W t d₀ g = fun y =>
      (g y * f.m (F y)) * lowerCorrectionForm G t d₀ g y
        (f.M (F y) (G.Z W (F y))) (f.M (F y) (G.Z W (F y))) := by
    funext y
    exact lowerFluxCorrection_as_quadratic G W t d₀ g y
  rw [he]
  exact (hg'.mul (hG.m.comp x hF)).mul ((hC.clm_apply hV).clm_apply hV)

/-- The new edge is zero outside the same regular collar used by the
uncut mass. This estimate uses no positive lower bound for core J. -/
theorem lowerFluxCorrection_collar (b : Box) (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (s : ℝ) (z : Space) (hz : z ∈ Set.Icc b.lo b.hi)
    (hχ : ∀ r ∈ Set.Icc (b.lo 0) (b.hi 0), b.χ r ^ 2 ≤ 1) :
    let x := event s z
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let V := f.M p (G.Z W p)
    (b.weight z < 1 → f.U p ∈ Ω) →
    (b.weight z < 1 → ∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (b.weight z < 1 → ∑ i, |a i| ≤ 1/4) →
    |b.slope z * lowerFluxCorrection G W t d₀ g x| ≤
      |b.slope z| * |g x * f.m p| * ((7/9 : ℝ) * f.A p V V) := by
  intro x p f a V hu hs ha
  by_cases h0 : b.slope z = 0
  · simp [h0]
  have hc := b.slope_supported_on_collar hz hχ h0
  let L := Ring.inverse (f.lowerClockMatrix p a)
  have he := f.lowerSide_inverse_diagonal_abs p a (hu hc) (hs hc) (ha hc) L
    (fun v => (f.lowerClockMatrix_ringInverse p a (hu hc) (hs hc) (ha hc) v).2) V
  change |b.slope z * (g x * f.m p * f.A p V (f.lowerSideMatrix p a (L V)))| ≤ _
  simp only [abs_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg (abs_nonneg (b.slope z)) (abs_nonneg (g x))) (abs_nonneg (f.m p)))

end MHDFourCusp.MHD.PressureWord.Top

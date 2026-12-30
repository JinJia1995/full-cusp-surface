import MHDFourCusp.TiltedLowerQ0OrdinaryWork
import MHDFourCusp.TiltedAffineMixed
import MHDFourCusp.EntranceTimeAllRows
import MHDFourCusp.EntranceTimeSlope
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy.Fields
open Cusp

/-- Non-J q uses the already existing M image, not the unprojected
fine row and not a spacing-weighted copy of q. -/
theorem lower_nonJ_pair_adjoint (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (L : Mat)
    (hR : ∀ w, f.lowerClockMatrix p a (L w) = w)
    (hL : ∀ w, L (f.lowerClockMatrix p a w) = w) (z q : State) :
    let K := f.lowerClockMatrix p a
    let N := K - f.m p • f.M p
    f.A p (f.M p z) (L (N q)) = f.A p (N z) (L (f.M p q)) := by
  intro K N
  have hx : A f p (K z) (L (f.M p q)) = f.A p z (f.M p q) := by
    rw [f.lowerClockMatrix_adj p a hu z (L (f.M p q)), hR]
  simp only [N, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    map_sub, map_smul, hx]
  have hm : f.A p (f.M p z) q = f.A p z (f.M p q) := normal_adj hu z q
  rw [show L (K q) = q from hL q, hm]

/-- This test kills the pressure-gauge direction after the inverse clock,
without requiring that the inverse clock itself preserve that direction. -/
theorem lower_nonJ_pair_kernel (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (L : Mat)
    (hR : ∀ w, f.lowerClockMatrix p a (L w) = w)
    (hL : ∀ w, L (f.lowerClockMatrix p a w) = w) (z q : State)
    (hq : f.M p q = 0) :
    let N := f.lowerClockMatrix p a - f.m p • f.M p
    f.A p (f.M p z) (L (N q)) = 0 := by
  intro N
  rw [f.lower_nonJ_pair_adjoint p a hu L hR hL z q, hq, map_zero, map_zero]

end MHDFourCusp.MHD.PressureEnergy.Fields


namespace MHDFourCusp.MHD.PressureEnergy.Fields
open Cusp

theorem lower_nonJ_pair_principal_at_inverse (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (L : Mat)
    (hR : ∀ w, f.lowerClockMatrix p a (L w) = w)
    (hL : ∀ w, L (f.lowerClockMatrix p a w) = w) (z q R : State)
    (hQ : f.M p q = f.lowerClockMatrix p a z + R) :
    let N := f.lowerClockMatrix p a - f.m p • f.M p
    f.A p (f.M p z) (L (N q)) = f.A p (N z) z + f.A p (N z) (L R) := by
  intro N
  rw [f.lower_nonJ_pair_adjoint p a hu L hR hL z q, hQ, map_add, hL, map_add]

end MHDFourCusp.MHD.PressureEnergy.Fields



namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy)
open Divergence (dt)
open scoped ContDiff

/-- The non-J vector only needs the first, already tested, fine image. -/
def lowerNonJFineMap (c : SmallFrozen.Coeff) : Rows →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ State PressureRows.Bundle).comp
    ((frozenFineCLM c).comp fine)

theorem lowerNonJFineMap_apply (c : SmallFrozen.Coeff) (r : Rows) :
    lowerNonJFineMap c r = c.M ((extract r).v + ∑ i, c.C i ((extract r).compat i)) := by
  change (frozenFineCLM c (fine r)).1 = _
  rw [frozenFineCLM_apply] <;> rfl

theorem lowerNonJFineMap_signed (c : SmallFrozen.Coeff) (X : Column.Dir (Fin 2) → TimeData) :
    lowerNonJFineMap c (assemble (explicitJTimeRows c X)) =
      Coupling.imageZ c (explicitJTimeFine c X) := by
  rw [lowerNonJFineMap_apply, extract_assemble]
  rfl

theorem lowerNonJFineMap_geometry_units (c : SmallFrozen.Coeff) (ε : ℝ) (r : Rows) :
    lowerNonJFineMap (SmallFrozen.scaleCoeff ε c) (scaleRows ε 1 r) =
      ε • lowerNonJFineMap c r := by
  change (frozenFineCLM (SmallFrozen.scaleCoeff ε c) (fine (scaleRows ε 1 r))).1 =
    ε • (frozenFineCLM c (fine r)).1
  rw [frozenFineCLM_apply,frozenFineCLM_apply]
  exact congrArg Prod.fst (row_frozen_fine_scale ε ε 1 (one_mul ε) c r)

theorem lowerNonJFineMap_state_units (c : SmallFrozen.Coeff) (ε : ℝ) (he : ε ≠ 0) (r : Rows) :
    lowerNonJFineMap (SmallFrozen.scaleCoeff ε c) (scaleRows 1 ε⁻¹ r) =
      lowerNonJFineMap c r := by
  change (frozenFineCLM (SmallFrozen.scaleCoeff ε c) (fine (scaleRows 1 ε⁻¹ r))).1 =
    (frozenFineCLM c (fine r)).1
  rw [frozenFineCLM_apply,frozenFineCLM_apply]
  simpa only [one_smul,Prod.smul_fst] using
    congrArg Prod.fst (row_frozen_fine_scale ε 1 ε⁻¹ (inv_mul_cancel₀ he) c r)

/-- Formula (4) in the first fine image of the actual commuted time
source. Its principal term is the clock matrix applied to the actual Z,
not a raw symbol estimate. The former single lapse is already included. -/
theorem entrance_nonJ_time_image_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (hα : none ∈ α) (ht : t dt = 1)
    (hi : ∀ i : Axis, t (dy i) = 0)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧
      g (PressureRows.clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hZ : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (affineClock t d₀ g) y)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hP : ContDiffAt ℝ ∞ (nativeValue q ∘ affineClock t d₀ g) x)
    (hW : ∀ i : Axis, ContDiffAt ℝ ∞ (nativeSide q i ∘ affineClock t d₀ g) x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ affineClock t d₀ g) x)
    (hf : ContDiffAt ℝ ∞ (valueProjection q.e (q.V (affineClock t d₀ g x)))
      (state q (affineClock t d₀ g x))) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let d := q.data p
    let c := Top.c q p
    let W := Top.entranceWordColumn q t d₀ g α p
    let w := jet α z x
    let Z := c.Z W
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let R := nativeRhs q ∘ F
    let β := α.erase none
    let H := projectedLower q.e d (unpackValue w) +
      nonlinear α (valueProjection q.e d.V) z x
    let E := fun i => g x • fixedVMap d.V (jet β (step (sideIndex i) R) x) +
      fixedVMap d.V (lowerClock g β (step (sideIndex i) R) x +
        lowerClock (fun y => -a y i) β (step none R) x) - a x i • H
    let rest := q.J p • step none (fun y => actualTimeRowsSlope q.e (z y) (g y) (a y) w) x +
      step none (fun y => actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w) x
    let K := (Top.base q).fields.lowerClockMatrix p (a x)
    let rate := -(α.count none : ℝ) * D dt (q.J ∘ F) x
    lowerNonJFineMap c
      (g x • (-(α.count none : ℝ) • step none (entrancePressureOperator q t d₀ g) x (Pi.single none w))) =
      rate • (K Z - clockρ c (a x) • clockT c E + clockC c (a x) (clockd c E)) +
        (-(α.count none : ℝ) * g x) • lowerNonJFineMap c rest := by
  intro F p z d c W w Z a R β H E rest K rate
  have hall := entrance_all_time_rows_signed q t d₀ g x α ht hInv h hZ hg ha
  have hform := (actual_affine_clock_joint_formula q t d₀ g x α hα ht hi hg ha h0 hc hv hP hW hR hZ hf).1
  have hword : W = valueColumn (unpackValue w) := Top.entranceWordColumn_at q t d₀ g α x ht hInv
  have hK : K Z = Z - clockD c (a x) Z := rfl
  change Coupling.imageZ c (explicitJTimeFine c (clockInput (a x) (valueColumn (unpackValue w)))) =
    c.Z (valueColumn (unpackValue w)) - clockD c (a x) (c.Z (valueColumn (unpackValue w))) -
      clockρ c (a x) • clockT c E + clockC c (a x) (clockd c E) at hform
  rw [← hword] at hform
  change _ = Z - clockD c (a x) Z - clockρ c (a x) • clockT c E +
    clockC c (a x) (clockd c E) at hform
  change _ = rate • (K Z - clockρ c (a x) • clockT c E + clockC c (a x) (clockd c E)) + _ at ⊢
  rw [hall, map_add, map_smul, map_smul, lowerNonJFineMap_signed]
  rw [hK]
  simpa only [a,c,W,rate,rest,F,p,z,w] using
    congrArg (fun u : State => rate • u + (-(α.count none : ℝ) * g x) • lowerNonJFineMap c rest) hform

/-- Collect the exact fine projections of the two held-time derivatives.
The zero-spacing intercept and the explicit-J slope are not treated
as the same source. -/
theorem nonJ_slope_and_intercept_step (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (w : Q)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x) :
    let z := state q ∘ affineClock t d₀ g
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let Rₛ := fun y => actualTimeRowsSlope q.e (z y) (g y) (a y) w
    let R₀ := fun y => actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w
    fine (step none Rₛ x) = step none (fun y => actualTimeSlope q.e (z y) (g y) (a y) w) x ∧
      fine (step none R₀ x) =
        step none (fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w) x := by
  intro z a Rₛ R₀
  have hrow (J : ℝ) : ContDiffAt ℝ ∞
      (fun y => actualTimeRows q.e (atSpacing (z y) J) (g y) (a y) w) x := by
    let θ := fun y => (atSpacing (z y) J, g y, a y)
    have hreg : (symbols q.e).RegularAt (atSpacing (z x) J) :=
      ⟨h.regular.R,h.regular.Λ,h.regular.M,h.regular.D⟩
    have hzs : ContDiffAt ℝ ∞ (fun y => atSpacing (z y) J) x :=
      hz.fst.prodMk ((contDiffAt_const.prodMk hz.snd.fst.snd).prodMk hz.snd.snd)
    have hθ : ContDiffAt ℝ ∞ θ x := hzs.prodMk (hg.prodMk (contDiffAt_pi.mpr ha))
    have hs := ((tiltedCoeff_smooth q.e (θ x) hreg hn).comp x hθ).clm_apply
      (contDiffAt_const (c := (Pi.single none w : Grad Q)))
    simpa only [Function.comp_apply, θ, timeRows_tiltedCoeff] using hs
  have hRs : ContDiffAt ℝ ∞ Rₛ x := by
    have hs : Rₛ = fun y => actualTimeRows q.e (atSpacing (z y) 1) (g y) (a y) w -
      actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w := by
      funext y
      have h₁ := actual_time_rows_affine q.e (atSpacing (z y) 1) (g y) (a y) w
      change actualTimeRows q.e (atSpacing (z y) 1) (g y) (a y) w =
        (1:ℝ) • actualTimeRowsSlope q.e (atSpacing (z y) 1) (g y) (a y) w +
          actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w at h₁
      have he : actualTimeRowsSlope q.e (atSpacing (z y) 1) (g y) (a y) w =
          actualTimeRowsSlope q.e (z y) (g y) (a y) w := by
        unfold actualTimeRowsSlope
        rw [coeff_atSpacing]
        rfl
      rw [h₁, one_smul, he, add_sub_cancel_right] <;> rfl
    rw [hs]
    exact (hrow 1).sub (hrow 0)
  have hs := (jet_linear hRs fine ([none] : Word)).symm
  have h0 := (jet_linear (hrow 0) fine ([none] : Word)).symm
  change fine (step none Rₛ x) = step none (fun y => fine (Rₛ y)) x at hs
  change fine (step none R₀ x) = step none (fun y => fine (R₀ y)) x at h0
  constructor
  · simpa only [Rₛ,timeSlope_fine] using hs
  · exact h0

end MHDFourCusp.MHD.PressureWord.Recovery.Product

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open Recovery.Product
open PressureEnergy (Graph Col Dir Mat)
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open scoped ContDiff

/-- The normal compatibility curl contributes to the non-J source;
no transverse curl belongs to this vector. -/
def lowerNonJCurl (c : PressureEnergy.Coeff) (X : PressureEnergy.Dir → Col) : State :=
  c.M (∑ i, c.C i (normalCurl X i • c.V))

theorem lower_nonJ_M_row_split (q : Chart) (G : Graph) (W : Point → Col)
    (p : Point) (r : Rows) (hr : StripNorm.rowError (G.c p) (PressureEnergy.Graph.diff W p) = extract r) :
    let c := G.c p
    let X := PressureEnergy.Graph.diff W p
    let e := lowerCurlRows c X
    c.M (c.Q e (W p) (G.change p)) =
      lowerNonJFineMap c r - lowerNonJCurl c X + c.M (c.T (W p) (G.change p .a)) := by
  intro c X e
  change StripNorm.rowError c X = extract r at hr
  simp only [Column.Coeff.Q, e, lowerCurlRows, lowerNativeRows, hr,
    map_sub, Finset.sum_sub_distrib, map_add, lowerNonJFineMap_apply, lowerNonJCurl]
  abel

theorem lower_nonJ_curl_size (c : PressureEnergy.Coeff) (X : PressureEnergy.Dir → Col)
    (P ε : ℝ) (hP : 0 ≤ P)
    (hM : ‖c.M‖ ≤ P) (hC : ∀ i, ‖c.C i‖ ≤ P) (hV : ‖c.V‖ ≤ P*ε^2) :
    ‖lowerNonJCurl c X‖ ≤ P^3 * (ε^2 * (∑ i, |normalCurl X i|)) := by
  unfold lowerNonJCurl
  apply (c.M.le_opNorm _).trans
  have hsum : ‖∑ i, c.C i (normalCurl X i • c.V)‖ ≤
      (P^2 * ε^2) * ∑ i, |normalCurl X i| := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    have hv := ((c.C i).le_opNorm c.V).trans
      (mul_le_mul (hC i) hV (norm_nonneg _) hP)
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_eq (by ring)
  exact (mul_le_mul hM hsum (norm_nonneg _) hP).trans_eq (by ring)

/-- The same mass upper bound for the non-J pairing costs one square
root on the test side. It does not add any factor to the source side. -/
theorem lower_nonJ_test_from_time_mass (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (E : State) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let r := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    0 < f.J p →
    Real.sqrt (f.J p) * |2 * f.A p (N₀ (G.Z W p)) (L E)| ≤
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * r * ‖E‖ := by
  intro p f a L N₀ r hu hs ha hd hmult hJ
  let σ := Real.sqrt (f.J p)
  let A := f.A p (N₀ (G.Z W p)) (L E)
  let z := Real.sqrt ‖f.A p‖
  have hJσ : σ^2 = f.J p := Real.sq_sqrt hJ.le
  have hσ : 0 < σ := Real.sqrt_pos_of_pos hJ
  have h0 := lower_q₀_any_input_from_time_mass G W t d₀ g x E hu hs ha hd hmult hJ.le
  change |f.J p * A| ≤ r * Real.sqrt (f.J p * f.A p E (L E)) at h0
  have hl := f.lower_sqrt_corrected_metric_from_norm p a hu hs ha L
    (fun v => (f.lowerClockMatrix_ringInverse p a hu hs ha v).2) hJ.le E
  change Real.sqrt (f.J p * f.A p E (L E)) ≤ (4/3:ℝ)*z*(σ*‖E‖) at hl
  have hbound := h0.trans (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _))
  rw [abs_mul,abs_of_nonneg hJ.le,← hJσ] at hbound
  change σ * |2*A| ≤ (8/3:ℝ) * z*r*‖E‖
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply le_of_mul_le_mul_left ?_ hσ
  calc
    _ = 2 * (σ^2 * |A|) := by ring
    _ ≤ 2 * (r*((4/3:ℝ)*z*(σ*‖E‖))) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by ring

/-- A strong bound on a non-J source consumes half a spacing power
in the pairing, in addition to the source's own shift, if any. -/
theorem lower_nonJ_work_from_strong (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (E : State)
    (m r s B : ℝ) (hm : 0 < m) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let mass := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ≤ f.J p →
    m ^ (r-s) * ‖E‖ ≤ B →
    (m ^ r)^2 * |2 * f.A p (N₀ (G.Z W p)) (L E)| ≤
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * m ^ (s-1/2) * (m ^ r * mass) * B := by
  intro p f a L N₀ mass hu hs ha hd hmult hmJ hB
  let A := |2 * f.A p (N₀ (G.Z W p)) (L E)|
  let z := Real.sqrt ‖f.A p‖
  let u := m^r
  let v := m^(r-s)
  let k := m^(s-1/2)
  let s₀ := Real.sqrt m
  have hA := lower_nonJ_test_from_time_mass G W t d₀ g x E hu hs ha hd hmult (hm.trans_le hmJ)
  change Real.sqrt (f.J p) * A ≤ (8/3:ℝ)*z*mass*‖E‖ at hA
  have hweak := (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmJ) (abs_nonneg _)).trans hA
  change s₀*A ≤ (8/3:ℝ)*z*mass*‖E‖ at hweak
  have huv : k*v*s₀ = u := by
    unfold k v s₀ u
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hm,← Real.rpow_add hm]
    congr 1
    ring
  have hk₀ : 0 ≤ k := Real.rpow_nonneg hm.le _
  have hv₀ : 0 ≤ v := Real.rpow_nonneg hm.le _
  have hu₀ : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
  have hmass₀ : 0 ≤ mass := Real.sqrt_nonneg _
  change u^2*A ≤ (8/3 : ℝ)* z * k * (u*mass) * B
  calc
    _ = (u*k*v)*(s₀*A) := by rw [pow_two, ← huv] <;> ring
    _ ≤ (u*k*v)*((8/3:ℝ)*z*mass*‖E‖) := mul_le_mul_of_nonneg_left hweak (by positivity)
    _ = ((8/3:ℝ)*z*k*(u*mass))*(v*‖E‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

/-- Both weak factors cost one full power. This is useful only when
the independently proved fine source gain compensates it. -/
theorem lower_nonJ_work_from_weak (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (E : State)
    (m r s B : ℝ) (hm : 0 < m) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let mass := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ≤ f.J p →
    m ^ (r-s) * (Real.sqrt (f.J p) * ‖E‖) ≤ B →
    (m ^ r)^2 * |2 * f.A p (N₀ (G.Z W p)) (L E)| ≤
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * m ^ (s-1) * (m ^ r * mass) * B := by
  intro p f a L N₀ mass hu hs ha hd hmult hmJ hB
  have hh : m ^ (r-(s-1/2)) * ‖E‖ ≤ B := calc
    _ = m ^ (r-s) * (Real.sqrt m * ‖E‖) := by
      rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hm]
      congr 1
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmJ)
      (norm_nonneg _)) (Real.rpow_nonneg hm.le _)).trans hB
  have hpaid := lower_nonJ_work_from_strong G W t d₀ g x E m r (s-1/2) B hm hu hs ha hd hmult hmJ hh
  simpa only [show s-1/2-1/2 = s-1 by ring] using hpaid

theorem entrance_nonJ_normal_curl_source (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hJ : ContDiffAt ℝ ∞ (q.J ∘ affineClock t d₀ g) x)
    (hK : ∀ i, ContDiffAt ℝ ∞ (q.K i ∘ affineClock t d₀ g) x)
    (hW : ∀ i, ContDiffAt ℝ ∞ (q.W i ∘ affineClock t d₀ g) x)
    (hdJ : DifferentiableAt ℝ (nativeAffineWord t d₀ g α q.J) (affineClock t d₀ g x))
    (hdK : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.K i)) (affineClock t d₀ g x))
    (hdW : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.W i)) (affineClock t d₀ g x))
    (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m ε Γ P : ℝ)
    (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hΓ : 0 ≤ Γ)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hSmall : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hi : Tendsto (fun z => clockChange t dt (fun u => (g u)⁻¹) (z-d₀))
      (𝓝 (affineClock t d₀ g x)) (𝓝 x))
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hclockG : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := ℝ × PressureRows.Slopes) (entranceClockSlope t g i)) x‖ ≤ Γ)
    (hclockW : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Fin 2 → State) (entranceClockSlope t g i)) x‖ ≤ Γ) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let X := Graph.diff W p
    m ^ (Recovery.Product.power α + 3/10) * ‖lowerNonJCurl (G.c p) X‖ ≤
      18 * P^3 * ε * ((2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)) := by
  intro F p G W X
  let HJ := nativeAffineWord t d₀ g α q.J
  let HK := fun i => nativeAffineWord t d₀ g α (q.K i)
  let HW := fun i => nativeAffineWord t d₀ g α (q.W i)
  let k := m ^ (Recovery.Product.power α + 3/10)
  let J := q.J p
  have hKslot (i : Axis) : (X .a).k i = D db (HK i) p :=
    (entrance_column_curl_slots q t d₀ g x α .a hf hi hd).2.1 i
  have hJslot (i : Axis) : (X (.y i)).j = D (dy i) HJ p :=
    (entrance_column_curl_slots q t d₀ g x α (.y i) hf hi hd).1
  have hnorm (i : Axis) : normalCurl X i = D db (HK i) p - D (dy i) HJ p := by
    simp only [normalCurl, hKslot, hJslot]
  have hpool := native_affine_word_curls_weighted q t d₀ g x α ht hb hy hg hv hInv hl
    hJ hK hW hdJ hdK hdW N m ε Γ hm he hΓ hmJ hJ1 hα hf hclockG hclockW
  change k * (ε * (∑ i : Axis, |D db (HK i) p - D (dy i) HJ p|) +
      ε * (∑ i : Axis, ∑ j : Axis, |D (dy i) (HK j) p - D (dy j) (HK i) p|) +
      Real.sqrt J *
        (∑ i : Axis, ∑ j : Axis, ‖D (dy i) (HW j) p - D (dy j) (HW i) p‖)) ≤
      18 * ((2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)) at hpool
  have hk : 0 ≤ k := Real.rpow_nonneg hm.le _
  have hdrop : k * (ε * ∑ i : Axis, |normalCurl X i|) ≤
      18 * ((2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)) := by
    simp_rw [hnorm]
    apply le_trans _ hpool
    apply mul_le_mul_of_nonneg_left _ hk
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hp : 0 ≤ P := zero_le_one.trans hSmall.one
  have hC : ∀ i, ‖(G.c p).C i‖ ≤ P := hSmall.C
  have hV : ‖(G.c p).V‖ ≤ P * ε^2 := hSmall.V
  have hM : ‖(G.c p).M‖ ≤ P := hSmall.M
  have hb' := lower_nonJ_curl_size (G.c p) X P ε hp hM hC hV
  change k * ‖lowerNonJCurl (G.c p) X‖ ≤ _
  calc
    _ ≤ k * (P^3 * (ε^2 * ∑ i, |normalCurl X i|)) :=
      mul_le_mul_of_nonneg_left hb' hk
    _ = (P^3*ε) * (k * (ε * ∑ i, |normalCurl X i|)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hdrop (by positivity)).trans_eq (by ring)


/-- Pay the normal curl from the strong source estimate. The input
already has the geometric normalization; no division of the source
by the spacing and no additional lapse are used. -/
theorem entrance_nonJ_normal_curl_work_of_paid (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (cut : ℝ → ℝ) (ν m B : ℝ) (hm : 0 < m) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let X := PressureEnergy.Graph.diff W p
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let mass := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    let E := -(g x • lowerNonJCurl (G.c p) X)
    q.Valid p →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ≤ f.J p →
    m ^ (power α+3/10) * ‖lowerNonJCurl (G.c p) X‖ ≤ B →
    (m ^ power α)^2 * |2 * f.A p (N₀ (G.Z W p)) (L E)| ≤
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * m ^ (-(4/5 : ℝ)) *
        (m ^ power α * mass) * (|g x| * B) := by
  intro p G W X f a L N₀ mass E hv hs ha hd hmult hmJ hB
  have hE : m ^ (power α-(-(3/10 : ℝ))) * ‖E‖ ≤ |g x| * B := by
    simp only [E,norm_neg,norm_smul,Real.norm_eq_abs,sub_neg_eq_add]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
  have hb := lower_nonJ_work_from_strong G W t d₀ g x E m (power α) (-(3/10 : ℝ)) (|g x| * B) hm
    hv.ambient hs ha hd hmult hmJ hE
  simpa only [show -(3/10 : ℝ)-1/2 = -(4/5 : ℝ) by norm_num] using hb

def lowerNonJCoeffGeom (c : PressureEnergy.Coeff) (w : Col)
    (δ : Column.Change (Fin 2) State) : State :=
  c.M (- ∑ i, w.k i • (δ.C i c.V + c.C i δ.V))

def lowerNonJCoeffState (c : PressureEnergy.Coeff) (w : Col)
    (δ : Column.Change (Fin 2) State) : State :=
  c.M (δ.M w.v + ∑ i, δ.C i (w.w i))

theorem lower_nonJ_coeff_split (c : PressureEnergy.Coeff) (w : Col)
    (δ : Column.Change (Fin 2) State) :
    c.M (c.T w δ) = lowerNonJCoeffState c w δ + lowerNonJCoeffGeom c w δ := by
  unfold Column.Coeff.T Column.Coeff.Y lowerNonJCoeffGeom lowerNonJCoeffState
  simp only [map_add,map_sub,map_neg,map_smul,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  abel

/-- Only the geometry part of the old-word coefficient source is used
as a strong input here. The state part must be treated separately. -/
theorem lower_nonJ_coeff_geom_norm (q : Chart) (p : Point) (w : Q)
    {P ε : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (h : SmallChange.Bounds q p ε P) :
    let c := Top.c q p
    let δ := (base q).change p .a
    let wε := SmallDensity.scaled ε w
    ‖lowerNonJCoeffGeom c (StripNorm.column w) δ‖ ≤
      (4*P^3*ε) * ‖wε - Frame.πH (Fin 2) State wε‖ := by
  intro c δ wε
  let u := StripNorm.column w
  let Y := ‖wε - Frame.πH (Fin 2) State wε‖
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have hgeo (i : Fin 2) : ε * |u.k i| ≤ Y := by
    change ε * |u.k i| ≤ ‖wε - Frame.πH (Fin 2) State wε‖
    let w' := wε - Frame.πH (Fin 2) State wε
    have h₁ : ‖w'.2.1.2 i‖ ≤ ‖w'‖ :=
      (norm_le_pi_norm w'.2.1.2 i).trans
        ((norm_snd_le w'.2.1).trans ((norm_fst_le w'.2).trans (norm_snd_le w')))
    have hk' : w'.2.1.2 i = ε * u.k i := by
      dsimp only [w']
      rw [Frame.complement] <;> rfl
    rw [hk'] at h₁
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg he] using h₁
  have hrow (i : Fin 2) : ‖δ.C i c.V + c.C i δ.V‖ ≤ (2*P^2) * ε^2 := by
    have h₁ := ((δ.C i).le_opNorm c.V).trans (mul_le_mul (h.dC .a i) h.V (norm_nonneg _) (mul_nonneg hP he))
    have h₂ := ((c.C i).le_opNorm δ.V).trans (mul_le_mul (h.C i) (h.dV .a)
      (norm_nonneg _) hP)
    calc
      _ ≤ (P*ε)*(P*ε^2) + P*(P*ε^2) := (norm_add_le _ _).trans (add_le_add h₁ h₂)
      _ = (P^2*ε^2)*(ε+1) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith only [he₁] : ε+1 ≤ 2) (by positivity)).trans_eq (by ring)
  have hmul (i : Fin 2) : ‖u.k i • (δ.C i c.V + c.C i δ.V)‖ ≤ (2*P^2*ε)*Y := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |u.k i| * ((2*P^2)*ε^2) := mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
      _ = (2*P^2*ε) * (ε*|u.k i|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgeo i) (by positivity)
  change ‖c.M (-∑ i, u.k i • (δ.C i c.V + c.C i δ.V))‖ ≤ (4*P^3*ε)*Y
  rw [map_neg,norm_neg]
  refine (c.M.le_opNorm _).trans ?_
  have hsum : ‖∑ i : Fin 2, u.k i • (δ.C i c.V + c.C i δ.V)‖ ≤
      ∑ _ : Fin 2, (2*P^2*ε)*Y :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hmul i)
  simp only [Fin.sum_univ_two] at hsum ⊢
  exact (mul_le_mul h.M hsum (norm_nonneg _) hP).trans_eq (by ring)

theorem entrance_nonJ_geom_coeff_source (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (N : ℕ) (m ε P : ℝ) (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (ht : t dt = 1)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hα : 0 < α.length) (hN : α.length ≤ N) :
    let F := affineClock t d₀ g
    let p := F x
    let G := base q
    let W := entranceWordColumn q t d₀ g α
    m ≤ q.J p → q.J p ≤ 1 → SmallChange.Bounds q p ε P →
    m ^ power α * ‖lowerNonJCoeffGeom (G.c p) (W p) (G.change p .a)‖ ≤
      (4*P^3*ε) * pulledScaledSize q F ε N m x := by
  intro F p G W hmin hJ hSmall
  let w := pulledStateJet q F α x
  have hW : W p = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hInv
  have hGeo := (pulled_scaled_geometry_and_state q F ε x hm (hm.le.trans hmin) hJ hα hN).1
  rw [hW]
  have hu := lower_nonJ_coeff_geom_norm q p w he he₁ hSmall
  have hP : 0 ≤ P := zero_le_one.trans hSmall.one
  let s := ‖SmallDensity.scaled ε w - Frame.πH (Fin 2) State (SmallDensity.scaled ε w)‖
  change ‖lowerNonJCoeffGeom (G.c p) (StripNorm.column w) (G.change p .a)‖ ≤
    (4*P^3*ε)*s at hu
  calc
    _ ≤ m ^ power α * ((4*P^3*ε)*s) := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hm.le _)
    _ = (4*P^3*ε)*(m ^ power α * s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hGeo (by positivity)

/-- Split the actual non-J source into the ordinary native fine image,
true normal curl and coefficient derivative on the old word. The signed
pressure commutator is not replaced by an independently chosen row. -/
theorem entrance_nonJ_M_source_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (cut : ℝ → ℝ) (ν : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hZ : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hP : ContDiffAt ℝ ∞ (entrancePressureOperator q t d₀ g) x)
    (hF : (fun y => entrancePressureOperator q t d₀ g y
        (gradient (state q ∘ affineClock t d₀ g) y)) =ᶠ[𝓝 x]
      forcing q.e ∘ (state q ∘ affineClock t d₀ g))
    (hα : 2 ≤ α.length) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let X := PressureEnergy.Graph.diff W p
    let P := entrancePressureOperator q t d₀ g
    let c := G.c p
    let e := lowerCurlRows c X
    let out := lowerNonJFineMap c
    let r₀ := jet α (forcing q.e ∘ z) x - jet α P x (gradient z x)
    let rt := -(α.count none : ℝ) • step none P x (Pi.single none (jet α z x))
    let ro := clockOther α P z x
    let ri := interior 2 α P (gradient z) x
    g x • c.M (c.Q e (W p) (G.change p)) =
      out (g x • r₀) + out (g x • rt) - out (g x • ro) - out (g x • ri) -
        g x • lowerNonJCurl c X +
        g x • lowerNonJCoeffState c (W p) (G.change p .a) +
        g x • lowerNonJCoeffGeom c (W p) (G.change p .a) := by
  intro F p z G W X P c e out r₀ rt ro ri
  have hr := entrance_commuted_rows q t d₀ g x α ht hb hy hg h0 hgb hInv hL hZ hP hF hα
  have hr' : StripNorm.rowError c X = extract (r₀ + rt - ro - ri) := by
    change StripNorm.rowError c X = extract _ at hr
    rw [hr]
    congr 1
    dsimp only [r₀,rt,ro,ri,P,z,F]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, neg_smul, sub_eq_add_neg]
  have hM := lower_nonJ_M_row_split q G W p (r₀ + rt - ro - ri) hr'
  change c.M (c.Q e (W p) (G.change p)) =
    out (r₀+rt-ro-ri) - lowerNonJCurl c X + c.M (c.T (W p) (G.change p .a)) at hM
  rw [hM,lower_nonJ_coeff_split]
  simp only [map_add,map_sub,map_smul,smul_sub,smul_add]
  abel

/-- Once the actual signed source has been split by formula (4), its
principal part pairs with exactly the Z part of the corrected lower
time mass. The held-time remainder and the true mixed source are kept. -/
theorem entrance_nonJ_time_work_from_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (cut : ℝ → ℝ) (ν : ℝ) (mix rest : State)
    (hstate : q.Valid (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    let c := G.c p
    let Z := G.Z W p
    let a := lowerClockSlope t g x
    let K := f.lowerClockMatrix p a
    let N₀ := K - f.m p • f.M p
    let L := Ring.inverse K
    let rate := -(α.count none : ℝ) * D dt (q.J ∘ F) x
    let E := lowerNonJFineMap c (g x • (-(α.count none : ℝ) •
      step none (entrancePressureOperator q t d₀ g) x (Pi.single none (jet α (state q ∘ F) x))))
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    E = rate • (K Z + mix) + rest →
    2 * f.A p (N₀ Z) (L E) =
      2 * rate * f.A p (N₀ Z) Z + 2 * f.A p (N₀ Z) (L (rate • mix + rest)) := by
  intro F p G W f c Z a K N₀ L rate E hs ha he
  have hu : f.U p ∈ Ω := hstate.ambient
  have hL : L (K Z) = Z := (f.lowerClockMatrix_ringInverse p a hu hs ha Z).1
  rw [he]
  simp only [smul_add,map_add,map_smul,smul_eq_mul,hL]
  ring

theorem entrance_nonJ_fine_interior_source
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
    m ^ (power α-3/5) * (Real.sqrt (q.J p) * ‖lowerNonJFineMap (c q p) R‖) ≤
      G * ‖lowerNonJFineMap c₁‖ * Γ * C₀ * S := by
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
  have hGeom (r : Rows) : lowerNonJFineMap (c q p) (scaleRows ε 1 r) =
      ε • lowerNonJFineMap c₁ r := by
    rw [hc,lowerNonJFineMap_geometry_units]
  have hState (r : Rows) : lowerNonJFineMap (c q p) (scaleRows 1 ε⁻¹ r) =
      lowerNonJFineMap c₁ r := by
    rw [hc,lowerNonJFineMap_state_units c₁ ε he.ne']
  exact hbound q t d₀ g x α m ε G Γ _ _
    hm hmin hJ he he₁ heq hnK hN hp hi h hs hg ha hr hLow hΓ hClock hG hGeom hState



/-- The true time remainder's first fine image: the intercept is strong,
and the slope is weak but is multiplied by the actual spacing outside its
derivative. Both source norms are the same estimates used in the
highest-order calculation, before pairing its tests. -/
theorem entrance_nonJ_held_time_source_norms
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) (N : ℕ)
    (m ε G K₀ Kₛ B : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hN : α.length ≤ N) (hα : 0 < α.length)
    (heq : q.e = e.scaled ε)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hG : |g x| ≤ G) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let θ : Point → InterceptParam := fun y => (LowerMatrix.normalized ε (z y),g y,a y)
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K₀ →
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ Kₛ →
    ‖step none θ x‖ ≤ B →
    let w := pulledStateJet q F α x
    let c₁ := (symbols e).coeff (θ x).1
    let j := q.J p
    let rs := step none (fun y => actualTimeRowsSlope q.e (z y) (g y) (a y) w) x
    let r₀ := step none (fun y => actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w) x
    let S := pulledScaledSize q F ε N m x
    let C₀ := G * (α.count none : ℝ) * ‖frozenFineCLM c₁‖ * K₀ * B
    let Cₛ := G * (α.count none : ℝ) * ‖frozenFineCLM c₁‖ * Kₛ * B
    let out := lowerNonJFineMap (c q p)
    let es := out (g x • (-(α.count none : ℝ) • rs))
    let e₀ := out (g x • (-(α.count none : ℝ) • r₀))
    m ^ power α * ‖e₀‖ ≤ C₀*S ∧
      m ^ power α * (Real.sqrt j * ‖es‖) ≤ Cₛ*S ∧
      out ((-(α.count none : ℝ) * g x) • (j • rs + r₀)) = j • es + e₀ := by
  intro F p z a θ hK₀ hKₛ hB w c₁ j rs r₀ S C₀ Cₛ out es e₀
  have h₀ := entrance_time_intercept_source_norm q e t d₀ g x α N m ε G K₀ B
    hm hmin hJ he he₁ hN hα heq hz hg hn ha hr hG hK₀ hB
  have hₛ := entrance_time_slope_source_norm q e t d₀ g x α N m ε G Kₛ B
    hm hmin hJ he he₁ hN hα heq hz hg hn ha hr hG hKₛ hB
  have hs := nonJ_slope_and_intercept_step q t d₀ g x w h hz hg hn ha
  let E₀ := g x • (-(α.count none : ℝ) • frozenFineCLM (c q p) (fine r₀))
  let Es := g x • (-(α.count none : ℝ) • frozenFineCLM (c q p) (fine rs))
  change fine rs = _ ∧ fine r₀ = _ at hs
  have H₀ : m ^ power α * ‖E₀‖ ≤ C₀*S := by
    unfold E₀
    rw [hs.2]
    exact h₀
  have Hs : m ^ power α * (Real.sqrt j * ‖Es‖) ≤ Cₛ*S := by
    unfold Es
    rw [hs.1]
    exact hₛ
  have he₀ : e₀ = E₀.1 := by
    change (frozenFineCLM (c q p) (fine (g x • (-(α.count none : ℝ) • r₀)))).1 = _
    simp only [map_smul, E₀, Prod.smul_fst]
  have hes : es = Es.1 := by
    change (frozenFineCLM (c q p) (fine (g x • (-(α.count none : ℝ) • rs)))).1 = _
    simp only [map_smul, Es, Prod.smul_fst]
  refine ⟨?_,?_,?_⟩
  · rw [he₀]
    exact (mul_le_mul_of_nonneg_left (norm_fst_le E₀) (Real.rpow_nonneg hm.le _)).trans H₀
  · rw [hes]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_fst_le Es) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hm.le _)).trans Hs
  · simp only [map_smul, map_add, smul_add, es,e₀, smul_smul]
    have h₁ : (-(α.count none : ℝ) * g x) * j = j * (g x * -(α.count none : ℝ)) := by ring
    have h₂ : -(α.count none : ℝ) * g x = g x * -(α.count none : ℝ) := by ring
    rw [h₁,h₂]

theorem entrance_lower_q₀_bridge_for_graph (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (E : State)
    (m r B : ℝ) (hm : 0 < m) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let mass := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ≤ f.J p →
    m ^ r * (Real.sqrt (f.J p) * ‖E‖) ≤ B →
    (m ^ r)^2 * |2 * f.J p * f.A p (N₀ (G.Z W p)) (L E)| ≤
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * (m ^ r * mass) * B := by
  intro p f a L N₀ mass hu hs ha hd hmult hmJ hB
  let u := m^r
  let z := Real.sqrt ‖f.A p‖
  let A := f.A p (N₀ (G.Z W p)) (L E)
  let b := Real.sqrt (f.J p) * ‖E‖
  have hJ : 0 ≤ f.J p := hm.le.trans hmJ
  have h₁ := lower_q₀_any_input_from_time_mass G W t d₀ g x E hu hs ha hd hmult hJ
  change |f.J p * A| ≤ mass * Real.sqrt (f.J p * f.A p E (L E)) at h₁
  have h₂ := f.lower_sqrt_corrected_metric_from_norm p a hu hs ha L
    (fun w => (f.lowerClockMatrix_ringInverse p a hu hs ha w).2) hJ E
  change Real.sqrt (f.J p * f.A p E (L E)) ≤ (4/3 : ℝ)*z*b at h₂
  have hA : |2*f.J p*A| ≤ (8/3:ℝ)*z*mass*b := by
    rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (h₁.trans
      (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _))) (by norm_num)).trans_eq (by ring)
  have hu₀ : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hz₀ : 0 ≤ z := Real.sqrt_nonneg _
  have hmass₀ : 0 ≤ mass := Real.sqrt_nonneg _
  change u*b ≤ B at hB
  change u^2 * |2*f.J p*A| ≤ (8/3 : ℝ)*z*(u*mass)*B
  calc
    _ ≤ u^2*((8/3:ℝ)*z*mass*b) := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
    _ = ((8/3:ℝ)*z*(u*mass))*(u*b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

/-- The held-time remainder uses the explicit J only on the slope.
The other input is paid as a strong vector in the same lower time mass. -/
theorem lower_nonJ_held_time_work (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (Es E₀ : State)
    (m r Bs B₀ : ℝ) (hm : 0 < m) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let mass := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ≤ f.J p →
    m ^ r * (Real.sqrt (f.J p) * ‖Es‖) ≤ Bs →
    m ^ r * ‖E₀‖ ≤ B₀ →
    (m ^ r)^2 * |2 * f.A p (N₀ (G.Z W p)) (L (f.J p • Es + E₀))| ≤
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * (m ^ r * mass) * (Bs + m ^ (-(1/2 : ℝ))*B₀) := by
  intro p f a L N₀ mass hu hs ha hd hmult hmJ hBs hB₀
  let A := f.A p (N₀ (G.Z W p))
  let u := m^r
  let C := (8/3:ℝ) * Real.sqrt ‖f.A p‖ * (u*mass)
  have hS' := entrance_lower_q₀_bridge_for_graph G W t d₀ g x Es m r Bs hm hu hs ha hd hmult hmJ hBs
  have hI := lower_nonJ_work_from_strong G W t d₀ g x E₀ m r 0 B₀ hm hu hs ha hd hmult hmJ
    (by simpa only [sub_zero] using hB₀)
  change u^2 * |2 * A (L (f.J p • Es + E₀))| ≤ C * (Bs + m ^ (-(1/2 : ℝ))*B₀)
  simp only [map_add, map_smul, smul_eq_mul, mul_add]
  calc
    _ ≤ u^2 * (|2*(f.J p*A (L Es))| + |2*A (L E₀)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg u)
    _ = u^2 * |2*(f.J p*A (L Es))| + u^2 * |2*A (L E₀)| := by ring
    _ ≤ C*Bs + C*(m ^ (-(1/2 : ℝ))*B₀) :=
      add_le_add (by simpa only [C,u,A,mul_assoc] using hS')
        (by simpa only [zero_sub,C,u,A,mul_assoc,mul_left_comm] using hI)
    _ = _ := by ring

/-- The signed fine time source paired on the true multiplier cut. Its
principal part is exactly the lower Z time form. -/
theorem entrance_nonJ_time_work_actual
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (cut : ℝ → ℝ) (ν : ℝ) (hα : none ∈ α) (ht : t dt = 1)
    (hi : ∀ i : Axis, t (dy i) = 0)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧
      g (PressureRows.clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hZ : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (affineClock t d₀ g) y)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hP : ContDiffAt ℝ ∞ (nativeValue q ∘ affineClock t d₀ g) x)
    (hW : ∀ i : Axis, ContDiffAt ℝ ∞ (nativeSide q i ∘ affineClock t d₀ g) x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ affineClock t d₀ g) x)
    (hf : ContDiffAt ℝ ∞ (valueProjection q.e (q.V (affineClock t d₀ g x)))
      (state q (affineClock t d₀ g x))) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let d := q.data p
    let c := Top.c q p
    let W := Top.entranceWordColumn q t d₀ g α p
    let w := jet α z x
    let Z := c.Z W
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let R := nativeRhs q ∘ F
    let β := α.erase none
    let H := projectedLower q.e d (unpackValue w) +
      nonlinear α (valueProjection q.e d.V) z x
    let E := fun i => g x • fixedVMap d.V (jet β (step (sideIndex i) R) x) +
      fixedVMap d.V (lowerClock g β (step (sideIndex i) R) x +
        lowerClock (fun y => -a y i) β (step none R) x) - a x i • H
    let rest := q.J p • step none (fun y => actualTimeRowsSlope q.e (z y) (g y) (a y) w) x +
      step none (fun y => actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w) x
    let f := (PressureEnergy.Solution.graph q cut ν).fields
    let K := f.lowerClockMatrix p (a x)
    let N₀ := K - f.m p • f.M p
    let L := Ring.inverse K
    let rate := -(α.count none : ℝ) * D dt (q.J ∘ F) x
    let mix := -clockρ c (a x) • clockT c E + clockC c (a x) (clockd c E)
    let out := lowerNonJFineMap c
    let S := out (g x • (-(α.count none : ℝ) •
      step none (entrancePressureOperator q t d₀ g) x (Pi.single none w)))
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a x i| ≤ 1/4) →
    2 * f.A p (N₀ Z) (L S) =
      2 * rate * f.A p (N₀ Z) Z +
        2 * f.A p (N₀ Z) (L (rate • mix + (-(α.count none : ℝ) * g x) • out rest)) := by
  intro F p z d c₀ W w Z a R β H E rest f K N₀ L rate mix out S hs htilt
  have hS := entrance_nonJ_time_image_split q t d₀ g x α hα ht hi hInv h hZ hg ha h0 hc hv hP hW hR hf
  change S = rate • (K Z - clockρ c₀ (a x) • clockT c₀ E +
    clockC c₀ (a x) (clockd c₀ E)) + (-(α.count none : ℝ) * g x) • out rest at hS
  have hu : f.U p ∈ Ω := h.valid.ambient
  have hL' : L (K Z) = Z := (f.lowerClockMatrix_ringInverse p (a x) hu hs htilt Z).1
  rw [hS]
  change _ = 2 * rate * f.A p (N₀ Z) Z +
    2 * f.A p (N₀ Z) (L (rate • (-clockρ c₀ (a x) • clockT c₀ E +
      clockC c₀ (a x) (clockd c₀ E)) + (-(α.count none : ℝ) * g x) • out rest))
  simp only [sub_eq_add_neg,neg_smul,smul_add,smul_neg,map_add,map_neg,map_smul,hL',smul_eq_mul]
  ring

end MHDFourCusp.MHD.PressureWord.Top

import MHDFourCusp.TiltedLowerSourceMetric

/-!
# The material column on a tilted lower cut

Write F for the affine clock, aᵢ for its side slope and ρ = 1 + ∑ aᵢ dᵢ.
A native yᵢ derivative of Z contains a time derivative of the pulled Z.
Transporting Uᵢ = ρ Yᵢ − aᵢ P Z instead cancels that derivative.  All
changes of coefficients are retained on the original column.  The
calculation takes place on the pullback and uses no inverse of J or ρ.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec partialD partial_eq)
open PressureRows (Chart Axis D HasD dy db clockChange)
open Divergence (dt)
open scoped ContDiff

namespace LowerMaterial

def rho (c : Coeff) (a : Axis → ℝ) : ℝ := 1 + ∑ j, a j * c.d j

def direction (c : Coeff) (a : Axis → ℝ) (s : ℝ) : Point :=
  rho c a • dt + s • (c.σ • db - ∑ j, c.d j • dy j)

def rate (G : Graph) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) : ℝ :=
  rho (G.c (affineClock t d₀ g x)) (lowerClockSlope t g x)

def tiltP (G : Graph) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (i : Axis) (x : Point) : State →L[ℝ] State :=
  lowerClockSlope t g x i • (G.c (affineClock t d₀ g x)).P

def U (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (i : Axis) (x : Point) : State :=
  let p := affineClock t d₀ g x
  rate G t d₀ g x • G.Y W i p - tiltP G t d₀ g i x (G.Z W p)

/-- Coefficient terms and the actual row error. The last two terms are
the derivatives of the change of unknown. -/
def remainder (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (i : Axis) (x : Point) : State :=
  let p := affineClock t d₀ g x
  let c := G.c p
  let L := direction c (lowerClockSlope t g x) (g x)
  let e := lowerCurlRows c (Graph.diff W p)
  (rho c (lowerClockSlope t g x) * g x) •
    (c.P (c.T (W p) (G.change p (.y i))) + c.ehat e i -
      (W p).k i • c.D₀ (fun j => (G.change p j).V)) +
    D L (rate G t d₀ g) x • G.Y W i p -
    D L (tiltP G t d₀ g i) x (G.Z W p)

/-- The transverse force on the native graph. The derivative of Z is
the full derivative, so its coefficient contribution has to be restored. -/
theorem native {G : Graph} {W : Point → Col} {p : Point}
    (h : G.Smooth W p) (hV : (G.c p).ℓ (G.c p).V = 0)
    (hw : ∀ i j, (G.c p).ℓ ((Graph.diff W p (.y i)).w j) = 0)
    (i : Axis) :
    let c := G.c p
    let e := lowerCurlRows c (Graph.diff W p)
    D (dt + c.σ • db - ∑ j, c.d j • dy j) (G.Y W i) p =
      -c.P (D (dy i) (G.Z W) p) +
      (c.P (c.T (W p) (G.change p (.y i))) + c.ehat e i -
        (W p).k i • c.D₀ (fun j => (G.change p j).V)) := by
  intro c e
  have hY : D (dt + c.σ • db - ∑ j, c.d j • dy j) (G.Y W i) p =
      TransportFlux.material c (G.curve W p) i := by
    simp only [D, map_add, map_smul, map_sub, map_sum]
    change c.D₀ (fun j => fderiv ℝ (G.Y W i) p (vec j)) = _
    simp_rw [← partial_eq (h.Y i)]
    rfl
  have hZ : D (dy i) (G.Z W) p =
      c.Z (Graph.diff W p (.y i)) + c.T (W p) (G.change p (.y i)) := by
    change fderiv ℝ (G.Z W) p (vec (.y i)) = _
    rw [← partial_eq h.Z, h.Z_deriv, Column.Coeff.dZ_restore]
  rw [hY, lower_actual_Y_source h, lower_actual_Y_force_projected hV hw, hZ, map_add]
  dsimp only [c, e]
  abel

theorem pull_direction (c : Coeff) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (ht : t dt = 1) (hb : t db = 0)
    (hy : ∀ i : Axis, t (dy i) = 0) (hg : DifferentiableAt ℝ g x)
    (hgt : D dt g x = 0) (hgb : D db g x = 0) :
    HasD x (direction c (lowerClockSlope t g x) (g x)) (affineClock t d₀ g)
      (g x • (dt + c.σ • db - ∑ j, c.d j • dy j)) := by
  let F := affineClock t d₀ g
  let a := lowerClockSlope t g x
  have hFt : HasD x dt F (g x • dt) := by
    simpa only [F, affineClock, add_zero] using
      (PressureRows.clockChange_time t dt g x hg ht hgt).add (HasD.const x dt d₀)
  have hFb : HasD x db F db := by
    simpa only [F, affineClock, hgb, mul_zero, zero_smul, add_zero] using
      (PressureRows.clockChange_side t dt g x db hg hb).add (HasD.const x db d₀)
  have hFi (i : Axis) : HasD x (dy i) F (dy i + a i • dt) := by
    simpa only [F, affineClock, a, lowerClockSlope, add_zero] using
      (PressureRows.clockChange_side t dt g x (dy i) hg (hy i)).add (HasD.const x (dy i) d₀)
  refine ⟨hFt.diff, ?_⟩
  change fderiv ℝ F x (direction c a (g x)) = _
  have ht' : fderiv ℝ F x dt = _ := hFt.value
  have hb' : fderiv ℝ F x db = _ := hFb.value
  have hi' (j : Axis) : fderiv ℝ F x (dy j) = _ := (hFi j).value
  simp only [direction, rho, map_add, map_sub, map_smul, map_sum, ht', hb', hi',
    Fin.sum_univ_two]
  module

private theorem coeff_smooth (q : Chart) (cut : ℝ → ℝ) (ν : ℝ)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (hg : ContDiffAt ℝ 2 g x)
    (hG : (PressureEnergy.Solution.graph q cut ν).FrameC1 (affineClock t d₀ g x)) :
    let G := PressureEnergy.Solution.graph q cut ν
    DifferentiableAt ℝ (rate G t d₀ g) x ∧
    ∀ i, DifferentiableAt ℝ (tiltP G t d₀ g i) x := by
  intro G
  let F := affineClock t d₀ g
  have hg₁ : ContDiffAt ℝ 1 g x := hg.of_le (by decide)
  have hF : ContDiffAt ℝ 1 F x := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiffAt_id.add ((t.contDiff.contDiffAt.mul (hg₁.sub contDiffAt_const)).smul
      contDiffAt_const)).add contDiffAt_const
  have ha (i : Axis) : ContDiffAt ℝ 1 (fun y => lowerClockSlope t g y i) x := by
    unfold lowerClockSlope D
    exact t.contDiff.contDiffAt.mul
      ((hg.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)
  have hρ : ContDiffAt ℝ 1 (rate G t d₀ g) x := by
    unfold rate rho
    exact contDiffAt_const.add (ContDiffAt.sum fun j _ => (ha j).mul ((hG.d j).comp x hF))
  have hP : ContDiffAt ℝ 1 (fun y => (G.c (F y)).P) x := by
    change ContDiffAt ℝ 1 (fun y => ContinuousLinearMap.id ℝ State -
      q.e.ℓ.smulRight (G.q (F y)).R) x
    exact contDiffAt_const.sub (contDiffAt_const.smulRight (hG.R.comp x hF))
  exact ⟨hρ.differentiableAt le_rfl, fun i => ((ha i).smul hP).differentiableAt le_rfl⟩

/-- The equation of the corrected column. The principal part only
differentiates the pulled Z in the three spatial directions. -/
theorem transport (q : Chart) (cut : ℝ → ℝ) (ν : ℝ)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (i : Axis) (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ 2 g x) (hgt : D dt g x = 0) (hgb : D db g x = 0)
    (hI : g (clockChange t dt g x) = g x) (hn : g x ≠ 0)
    (hg' : ContinuousAt g (clockChange t dt g x))
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) y) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let c := G.c p
    let a := lowerClockSlope t g x
    let L := direction c a (g x)
    let Z := G.Z W ∘ F
    G.FrameC1 p → Graph.ColumnC1 W p →
    HasD x L (U G W t d₀ g i)
      (remainder G W t d₀ g i x -
        (rho c a * g x) • c.P (D (dy i) Z x) -
        (a i * g x) • c.P (c.σ • D db Z x - ∑ j, c.d j • D (dy j) Z x)) := by
  intro F p G W c a L Z hG hW
  have h := hG.smooth hW
  have hw := entrance_lower_diff_gauge q t d₀ g cut ν x α ht hI hn hg' hv hs hW
  have hV : c.ℓ c.V = 0 := hv.self_of_nhds.base.residual
  have hg₁ := hg.differentiableAt (by decide)
  have hL := pull_direction c t d₀ g x ht hb hy hg₁ hgt hgb
  let N := dt + c.σ • db - ∑ j, c.d j • dy j
  have hY : HasD x L (G.Y W i ∘ F) (g x • D N (G.Y W i) p) := by
    have hd := (HasD.eval (h.Y i) (g x • N)).comp hL
    refine hd.change ?_
    simp only [D, map_smul] <;> rfl
  have hi : D (dy i) Z x =
      D (dy i) (G.Z W) p + a i • D dt (G.Z W) p := by
    have hFi : HasD x (dy i) F (dy i + a i • dt) := by
      simpa only [F, affineClock, a, lowerClockSlope, add_zero] using
        (PressureRows.clockChange_side t dt g x (dy i) hg₁ (hy i)).add (HasD.const x (dy i) d₀)
    refine ((HasD.eval h.Z _).comp hFi).value.trans ?_
    simp only [D, map_add, map_smul] <;> rfl
  have ht' : D dt Z x = g x • D dt (G.Z W) p := by
    have hFt : HasD x dt F (g x • dt) := by
      simpa only [F, affineClock, add_zero] using
        (PressureRows.clockChange_time t dt g x hg₁ ht hgt).add (HasD.const x dt d₀)
    refine ((HasD.eval h.Z _).comp hFt).value.trans ?_
    simp only [D, map_smul] <;> rfl
  have hZ : D L Z x = rho c a • D dt Z x +
      g x • (c.σ • D db Z x - ∑ j, c.d j • D (dy j) Z x) := by
    simp only [L, direction, D, map_add, map_sub, map_smul, map_sum]
  obtain ⟨hr, hP⟩ := coeff_smooth q cut ν t d₀ g x hg hG
  have hdZ : DifferentiableAt ℝ Z x := h.Z.comp x hL.diff
  have hU := ((HasD.eval hr L).smul hY).sub ((HasD.eval (hP i) L).apply (HasD.eval hdZ L))
  refine hU.change ?_
  let e := lowerCurlRows c (Graph.diff W p)
  let B := c.P (c.T (W p) (G.change p (.y i))) + c.ehat e i -
    (W p).k i • c.D₀ (fun j => (G.change p j).V)
  have hN : D N (G.Y W i) p = -c.P (D (dy i) (G.Z W) p) + B := native h hV hw i
  change D L (rate G t d₀ g) x • G.Y W i p + rho c a • (g x • D N (G.Y W i) p) -
    (D L (tiltP G t d₀ g i) x (G.Z W p) + a i • c.P (D L Z x)) =
    ((rho c a * g x) • B + D L (rate G t d₀ g) x • G.Y W i p -
      D L (tiltP G t d₀ g i) x (G.Z W p)) - _ - _
  rw [hN, hZ, ht', hi]
  simp only [map_add, map_smul]
  module

/-- Physical length, with the square root of the spacing on each leg. -/
def lengthJ (G : Graph) (p : Point) (z : State) : ℝ :=
  Real.sqrt (G.fields.J p * G.fields.A p z z)

/-- A single spatial step is charged only to the new word. The
derivative of the matrix of Z multiplies the original jet. -/
def neighborCost (q : Chart) (G : Graph) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) (m r : ℝ) (j : Index) : ℝ :=
  let F := affineClock t d₀ g
  let p := F x
  let a := m ^ Recovery.Product.power α
  let b := m ^ Recovery.Product.power (j :: α)
  let v := G.Z (entranceWordColumn q t d₀ g (j :: α)) p
  let w := (D (Cartesian.e j) (lowerPackedZMap G ∘ F) x) (jet α (state q ∘ F) x)
  m ^ (-(9:ℝ)/10) * (((a*r)^2 + (b*lengthJ G p v)^2) / 2) +
    a^2 * (r*lengthJ G p w)

theorem pair {G : Graph} {p : Point} (hu : G.fields.U p ∈ Ω)
    (hJ : 0 ≤ G.fields.J p) (v w : State) :
    |G.fields.J p * G.fields.A p v w| ≤ lengthJ G p v * lengthJ G p w := by
  let u := G.fields.U p
  have hd (z : State) : |metric u z z| ≤ (1 : ℝ) * metric u z z := by
    rw [one_mul, abs_of_nonneg (ConeSpeed.metric_nonneg hu z)]
  have h := PressureEnergy.mixed_bound (P := ContinuousLinearMap.id ℝ State)
    (L := 1) hu (fun _ _ => rfl) hd v w
  rw [one_mul] at h
  rw [abs_mul, abs_of_nonneg hJ]
  refine (mul_le_mul_of_nonneg_left h hJ).trans_eq ?_
  simp only [lengthJ, Real.sqrt_mul hJ]
  change G.fields.J p * (PressureEnergy.size u v * PressureEnergy.size u w) =
    Real.sqrt (G.fields.J p) * PressureEnergy.size u v *
      (Real.sqrt (G.fields.J p) * PressureEnergy.size u w)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hJ]

/-- A linear functional is evaluated on the full force before taking
absolute values. The same coefficient K is used on all three spatial
directions. -/
private theorem work_split (B : State →L[ℝ] ℝ) (P : State →L[ℝ] State)
    (s r σ : ℝ) (d : Axis → ℝ) (R V : State) (X : Axis → State) (i : Axis)
    (C : ℝ) (H : Axis → ℝ) (hV : |B (P V)| ≤ C)
    (hX : ∀ j, |B (P (X j))| ≤ H j) :
    |B (R - s • P (X i) - r • P (σ • V - ∑ j, d j • X j))| ≤
      |B R| + |s| * H i + |r| * (|σ| * C + ∑ j, |d j| * H j) := by
  have hV' : |B (P (σ • V - ∑ j, d j • X j))| ≤
      |σ| * C + ∑ j, |d j| * H j := by
    simp only [map_sub, map_sum, map_smul, smul_eq_mul]
    apply (abs_sub _ _).trans
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
    · apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hX j) (abs_nonneg _)
  rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX i) (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hV' (abs_nonneg _)

/-- The weighted work on the very column used in the transport
equation. The projection bound concerns only the frozen physical frame.
There is no time neighbor, inverse spacing or derivative of a new word
on the right. -/
theorem weighted_work (q : Chart) (cut : ℝ → ℝ) (ν : ℝ)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (i : Axis) (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ 2 g x) (hgt : D dt g x = 0) (hgb : D db g x = 0)
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hg' : ContinuousAt g (clockChange t dt g x))
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) y)
    {m K : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1) (hK : 0 ≤ K) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let c := G.c p
    let a := lowerClockSlope t g x
    let L := direction c a (g x)
    let Y := U G W t d₀ g i
    let r := lengthJ G p (Y x)
    let R := remainder G W t d₀ g i x
    let w := m ^ Recovery.Product.power α
    let H := fun j => K * neighborCost q G t d₀ g x α m r j
    G.FrameC1 p → Graph.ColumnC1 W p →
    (∀ v, PressureEnergy.size (q.U p) (c.P v) ≤ K * PressureEnergy.size (q.U p) v) →
    w^2 * |G.fields.J p * G.fields.A p (Y x) (D L Y x)| ≤
      w^2 * (r * lengthJ G p R) +
      |rho c a * g x| * H (sideIndex i) +
      |a i * g x| * (|c.σ| * H normalIndex + ∑ j, |c.d j| * H (sideIndex j)) := by
  intro F p G W c a L Y r R w H hG hW hP
  let Z := G.Z W ∘ F
  let B := w^2 • (G.fields.J p • G.fields.A p (Y x))
  have hB (z : State) : |B z| = w^2 * |G.fields.J p * G.fields.A p (Y x) z| := by
    simp only [B, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg (sq_nonneg w)]
  have hJ : 0 ≤ G.fields.J p := hv.self_of_nhds.positive.le
  have hbound (z : State) : |B z| ≤ w^2 * (r * lengthJ G p z) := by
    rw [hB]
    exact mul_le_mul_of_nonneg_left (pair hG.state hJ (Y x) z) (sq_nonneg _)
  have hproj (z : State) : lengthJ G p (c.P z) ≤ K * lengthJ G p z := by
    simp only [lengthJ, Real.sqrt_mul hJ]
    rw [mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hP z) (Real.sqrt_nonneg _)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hF : DifferentiableAt ℝ F x :=
    (pull_direction c t d₀ g x ht hb hy (hg.differentiableAt (by decide)) hgt hgb).diff
  have hcost (j : Index) (hj : j ≠ none) :
      |B (c.P (D (Cartesian.e j) Z x))| ≤ H j := by
    let z := D (Cartesian.e j) Z x
    have hz : w^2 * (r * lengthJ G p z) ≤ neighborCost q G t d₀ g x α m r j :=
      entrance_lower_Z_weighted_neighbor q G t d₀ g x α j ht hi hF hG hs.self_of_nhds
        hJ hm hm₁ hj hr
    calc
      _ ≤ w^2 * (r * lengthJ G p (c.P z)) := hbound _
      _ ≤ w^2 * (r * (K * lengthJ G p z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hproj z) hr) (sq_nonneg _)
      _ = K * (w^2 * (r * lengthJ G p z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz hK
  have hd := transport q cut ν t d₀ g x α i ht hb hy hg hgt hgb hi.self_of_nhds.2
    hi.self_of_nhds.1 hg' hv hs hG hW
  have he : D L Y x = R - (rho c a * g x) • c.P (D (dy i) Z x) -
      (a i * g x) • c.P (c.σ • D db Z x - ∑ j, c.d j • D (dy j) Z x) := hd.value
  rw [← hB, he]
  exact (work_split B c.P (rho c a * g x) (a i * g x) c.σ c.d R (D db Z x)
    (fun j => D (dy j) Z x) i (H normalIndex) (fun j => H (sideIndex j))
    (hcost normalIndex (by decide)) (fun j => hcost (sideIndex j) (by simp [sideIndex]))).trans
    (add_le_add (add_le_add (hbound R) le_rfl) le_rfl)

open PressureEnergy (Flux totalDiv diagonal spaceDiv correctedNormal)

/-! ## Replacing the material part of the current -/

private def liftFlux (B : Flux) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) : Flux
  | .t => fun x => B .t (affineClock t d₀ g x) -
      ∑ i : Axis, lowerClockSlope t g x i * B (.y i) (affineClock t d₀ g x)
  | .a => fun x => g x * B .a (affineClock t d₀ g x)
  | .y i => fun x => g x * B (.y i) (affineClock t d₀ g x)

private theorem liftFlux_smooth (B : Flux) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (hg : ContDiffAt ℝ 2 g x)
    (hB : ∀ j, ContDiffAt ℝ 1 (B j) (affineClock t d₀ g x)) :
    ∀ j, ContDiffAt ℝ 1 (liftFlux B t d₀ g j) x := by
  let F := affineClock t d₀ g
  have hg₁ : ContDiffAt ℝ 1 g x := hg.of_le (by decide)
  have hF : ContDiffAt ℝ 1 F x := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiffAt_id.add ((t.contDiff.contDiffAt.mul (hg₁.sub contDiffAt_const)).smul
      contDiffAt_const)).add contDiffAt_const
  have ha (i : Axis) : ContDiffAt ℝ 1 (fun y => lowerClockSlope t g y i) x := by
    unfold lowerClockSlope D
    exact t.contDiff.contDiffAt.mul
      ((hg.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const)
  intro j
  cases j with
  | t =>
    unfold liftFlux
    exact ((hB .t).comp x hF).sub
      (ContDiffAt.sum fun i _ => (ha i).mul ((hB (.y i)).comp x hF))
  | a => exact hg₁.mul ((hB .a).comp x hF)
  | y i => exact hg₁.mul ((hB (.y i)).comp x hF)

def square (A : Point → LocalEnergy.Form State) (H : Axis → Point → State)
    (x : Point) : ℝ := ∑ i, A x (H i x) (H i x)

def defect (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) : ℝ :=
  let F := affineClock t d₀ g
  square (G.fields.A ∘ F) (U G W t d₀ g) x - G.squareY W (F x)

/-- Retain the corrected normal Z flux and replace the advected
quadratic form in every component, including the time component. -/
def current (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) : Flux := fun j x =>
  correctedNormal (affineLowerCurrent G W t d₀ g) (lowerFluxCorrection G W t d₀ g) j x +
    liftFlux G.advector t d₀ g j x * defect G W t d₀ g x

def mass (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) : ℝ :=
  let p := affineClock t d₀ g x
  lowerTiltedMass G W p (lowerClockSlope t g x) +
    rate G t d₀ g x * defect G W t d₀ g x

private theorem advector_time (G : Graph) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) :
    liftFlux G.advector t d₀ g .t x =
      G.fields.J (affineClock t d₀ g x) * rate G t d₀ g x := by
  simp only [liftFlux, Graph.advector, rate, rho, Fin.sum_univ_two]
  change G.fields.J _ - (_ + _) =
    G.fields.J _ * (1 + (lowerClockSlope t g x 0 * G.d 0 (affineClock t d₀ g x) +
      lowerClockSlope t g x 1 * G.d 1 (affineClock t d₀ g x)))
  ring

theorem current_time (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) :
    current G W t d₀ g .t x = G.fields.J (affineClock t d₀ g x) * mass G W t d₀ g x := by
  let p := affineClock t d₀ g x
  have ht : affineLowerCurrent G W t d₀ g .t x =
      G.fields.J p * lowerTiltedMass G W p (lowerClockSlope t g x) :=
    affineLowerCurrent_time G W t d₀ g x
  simp only [current, correctedNormal, ht, advector_time, mass, p]
  rw [mul_add, ← mul_assoc]

theorem rho_bounds (c : Coeff) (a : Axis → ℝ) (hd : ∀ i, |c.d i| ≤ (7/4 : ℝ))
    (ha : ∑ i, |a i| ≤ (1/4 : ℝ)) :
    9/16 ≤ rho c a ∧ rho c a ≤ 23/16 := by
  have h : |∑ i, a i * c.d i| ≤ (7/4 : ℝ) * ∑ i, |a i| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
  unfold rho
  constructor <;> linarith only [ha, (abs_le.mp h).1, (abs_le.mp h).2]

theorem mass_coercive (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let H := U G W t d₀ g
    let a := lowerClockSlope t g x
    f.U p ∈ Ω →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    (∀ i : Axis, |f.U p (v i.succ)| + ConeSpeed.speed (f.U p) ≤ 7/4) →
    (∀ i, |G.d i p| ≤ (7/4 : ℝ)) →
    (∑ i, |a i| ≤ (1/4 : ℝ)) →
    (1/16 : ℝ) * f.A p (G.Z W p) (G.Z W p) + (9/16 : ℝ) * square (f.A ∘ F) H x ≤
      mass G W t d₀ g x := by
  intro F p f H a hu hm hv hd ha
  let Z := G.Z W p
  have hz := lower_spacing_tilted_mass_positive f p a Z hu hm hv ha
  have h₀ : 0 ≤ square (f.A ∘ F) H x :=
    Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hu (H i x)
  have hρ : (9/16 : ℝ) ≤ 1 + ∑ i, a i * G.d i p := (rho_bounds (G.c p) a hd ha).1
  refine (add_le_add hz (mul_le_mul_of_nonneg_right hρ h₀)).trans_eq ?_
  change _ = lowerTiltedMass G W p a +
    (1 + ∑ i, a i * G.d i p) * (square (f.A ∘ F) H x - G.squareY W p)
  simp only [lowerTiltedMass, lowerSpacingMass, lowerSpacingSide, PressureEnergy.Fields.mass_apply,
    Fin.sum_univ_two]
  dsimp only [Z, f]
  ring

/-- The old transverse columns are controlled by the corrected
columns and Z. No additional smallness relative to the pressure
projection is required. -/
theorem recover_Y (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (K : ℝ) :
    let F := affineClock t d₀ g
    let p := F x
    let c := G.c p
    let f := G.fields
    let a := lowerClockSlope t g x
    let H := U G W t d₀ g
    let z := G.Z W p
    f.U p ∈ Ω →
    (∀ i, |G.d i p| ≤ (7/4 : ℝ)) →
    (∑ i, |a i| ≤ (1/4 : ℝ)) →
    PressureEnergy.size (f.U p) (c.P z) ≤ K * PressureEnergy.size (f.U p) z →
    G.squareY W p ≤ 8 * square (f.A ∘ F) H x + (K^2 / 2) * f.A p z z := by
  intro F p c f a H z hu hd ha hP
  let A := f.A p
  let Y := fun i => G.Y W i p
  have hρ := (rho_bounds c a hd ha).1
  have hρ₂ : (1/4 : ℝ) ≤ rho c a ^ 2 := by nlinarith only [hρ]
  have hpair (i : Axis) :
      A (Y i) (Y i) ≤ 8 * A (H i x) (H i x) + 8 * a i ^ 2 * A (c.P z) (c.P z) := by
    have he : rho c a • Y i = H i x + a i • c.P z := by
      change _ = (rho c a • Y i - a i • c.P z) + a i • c.P z
      rw [sub_add_cancel]
    have hdiff : 0 ≤ A (H i x - a i • c.P z) (H i x - a i • c.P z) :=
      ConeSpeed.metric_nonneg hu _
    have han : 0 ≤ A (Y i) (Y i) := ConeSpeed.metric_nonneg hu _
    have hsq : rho c a ^ 2 * A (Y i) (Y i) =
        A (H i x + a i • c.P z) (H i x + a i • c.P z) := by
      rw [← he]
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    simp only [map_sub, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at hsq hdiff
    linarith only [hsq, hdiff, mul_le_mul_of_nonneg_right hρ₂ han]
  have hPa : A (c.P z) (c.P z) ≤ K^2 * A z z := by
    have hh := pow_le_pow_left₀ (PressureEnergy.size_nonneg _ _) hP 2
    rw [mul_pow, PressureEnergy.size, PressureEnergy.size,
      Real.sq_sqrt (ConeSpeed.metric_nonneg hu (c.P z)),
      Real.sq_sqrt (ConeSpeed.metric_nonneg hu z)] at hh
    exact hh
  have hs : a 0 ^ 2 + a 1 ^ 2 ≤ 1/16 := by
    rw [Fin.sum_univ_two] at ha
    have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) ha 2
    rw [add_sq, sq_abs, sq_abs] at hh
    linarith only [hh, mul_nonneg (abs_nonneg (a 0)) (abs_nonneg (a 1))]
  have hsum := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ A (c.P z) (c.P z) from ConeSpeed.metric_nonneg hu _)
  change (∑ i, A (Y i) (Y i)) ≤ 8 * (∑ i, A (H i x) (H i x)) + (K^2 / 2) * A z z
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  linarith only [hpair 0, hpair 1, hsum, hPa]

/-- The earlier estimates charge the original mass T, whereas the
transport equation controls B. Keep the common factor ρ in front of
the square h of the transported variables. -/
private theorem mass_change {ρ y h z T B K : ℝ}
    (hρ : 9/16 ≤ ρ ∧ ρ ≤ 23/16) (hh : 0 ≤ h) (hz : 0 ≤ z)
    (hc : 1/16 * z + ρ*h ≤ B)
    (hy : y ≤ 8*h + (K^2/2)*z)
    (he : B = T + ρ*(h-y)) :
    T ≤ (8 + 12*K^2)*B := by
  have hp : 0 ≤ ρ := by linarith only [hρ.1]
  have hu : ρ*h ≤ B := (le_add_of_nonneg_left (by positivity : 0 ≤ 1/16*z)).trans hc
  have hv : z ≤ 16*B := by linarith only [hc, mul_nonneg hp hh]
  have h₁ := mul_le_mul_of_nonneg_left hy hp
  have h₂ := mul_le_mul_of_nonneg_right (show ρ ≤ 3/2 by linarith only [hρ.2])
    (show 0 ≤ K^2*z by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hv (sq_nonneg K)
  linarith only [he,hu,h₁,h₂,h₃]

/-- Recover the original unweighted mass from the mass whose time
derivative occurs in the corrected balance. This comparison remains
bounded as the physical spacing tends to zero. -/
theorem lower_mass_le_material (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (K : ℝ) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let c := G.c p
    let a := lowerClockSlope t g x
    let z := G.Z W p
    f.U p ∈ Ω →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ)) →
    (∑ i, |a i| ≤ (1/4 : ℝ)) →
    PressureEnergy.size (f.U p) (c.P z) ≤ K * PressureEnergy.size (f.U p) z →
    lowerTiltedMass G W p a ≤ (8 + 12*K^2) * mass G W t d₀ g x := by
  intro p f c a z hu hm hs hd ha hP
  let F := affineClock t d₀ g
  let H := U G W t d₀ g
  have hz : 0 ≤ f.A p z z := ConeSpeed.metric_nonneg hu z
  have hh : 0 ≤ square (f.A ∘ F) H x :=
    Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hu (H i x)
  have hρ := rho_bounds c a hd ha
  have hrec := recover_Y G W t d₀ g x K hu hd ha hP
  have hbase := lower_spacing_tilted_mass_positive f p a z hu hm hs ha
  have hc : (1/16 : ℝ)*f.A p z z + rho c a * square (f.A ∘ F) H x ≤
      mass G W t d₀ g x := by
    refine (add_le_add hbase (le_refl (rho c a * square (f.A ∘ F) H x))).trans_eq ?_
    change _ = lowerTiltedMass G W p a +
      rho c a * (square (f.A ∘ F) H x - G.squareY W p)
    have hr : rho c a = 1 + ∑ i, a i * G.d i p := rfl
    simp only [hr, lowerTiltedMass, lowerSpacingMass, lowerSpacingSide,
      PressureEnergy.Fields.mass_apply, Fin.sum_univ_two]
    dsimp only [z, f]
    ring
  exact mass_change hρ hh hz hc hrec rfl

/-! ## The exact divergence correction -/

private theorem derivative_square {x L : Point} {A : Point → LocalEnergy.Form State}
    {H : Axis → Point → State} (hA : DifferentiableAt ℝ A x)
    (hsym : ∀ v w, A x v w = A x w v) (hH : ∀ i, DifferentiableAt ℝ (H i) x) :
    HasD x L (square A H)
      ((∑ i, D L A x (H i x) (H i x)) + 2 * ∑ i, A x (H i x) (D L (H i) x)) := by
  have hi (i : Axis) : HasD x L (fun y => A y (H i y) (H i y))
      (D L A x (H i x) (H i x) + 2 * A x (H i x) (D L (H i) x)) := by
    refine (((HasD.eval hA L).apply (HasD.eval (hH i) L)).apply
      (HasD.eval (hH i) L)).change ?_
    rw [ContinuousLinearMap.add_apply, hsym (D L (H i) x)]
    ring
  unfold square
  simp only [Fin.sum_univ_two]
  refine ((hi 0).add (hi 1)).change ?_
  ring

private theorem advector_div (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) :
    let p := affineClock t d₀ g x
    G.FrameC1 p → Graph.ColumnC1 W p → G.spacingEquation p →
    totalDiv (liftFlux G.advector t d₀ g) x = g x * G.compression p := by
  intro p hG hW hj
  have hd := actual_entrance_clock_divergence t db d₀ g x (G.advector .t)
    (G.advector .a) (fun i => G.advector (.y i)) ht hb hy hg h0 hgb
    ((hG.advector .t).differentiableAt le_rfl)
    ((hG.advector .a).differentiableAt le_rfl)
    (fun i => (hG.advector (.y i)).differentiableAt le_rfl)
  have hdiv : totalDiv (liftFlux G.advector t d₀ g) x = g x * totalDiv G.advector p := by
    simpa only [totalDiv, spaceDiv, diagonal, vec, dt, db, dy, Divergence.dx, D,
      liftFlux, affineClock, lowerClockSlope, add_assoc] using hd
  have hcurve (j : PressureEnergy.Dir) :
      diagonal G.advector j p =
        deriv (TransportFlux.scalar (G.curve W p) j) 0 := by
    unfold diagonal
    rw [← partial_eq ((hG.advector j).differentiableAt le_rfl)]
    cases j <;> rfl
  rw [hdiv, ← (hG.smooth hW).compression_eq hj]
  simp only [totalDiv, spaceDiv, hcurve, TransportFlux.dy, ColumnFlux.divergence, add_assoc]

private theorem defect_div (G : Graph) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (B : Flux) (δ : Point → ℝ)
    (hB : ∀ j, DifferentiableAt ℝ (B j) x) (hδ : DifferentiableAt ℝ δ x)
    (hA : ∀ j, DifferentiableAt ℝ (liftFlux G.advector t d₀ g j) x) :
    let c := G.c (affineClock t d₀ g x)
    let A := liftFlux G.advector t d₀ g
    let L := direction c (lowerClockSlope t g x) (g x)
    totalDiv (fun j y => B j y + A j y * δ y) x =
      totalDiv B x + totalDiv A x * δ x + c.J * D L δ x := by
  intro c A L
  have hd (j : PressureEnergy.Dir) : diagonal (fun i y => B i y + A i y * δ y) j x =
      diagonal B j x + (diagonal A j x * δ x + A j x * D (vec j) δ x) := by
    exact ((HasD.eval (hB j) (vec j)).add
      ((HasD.eval (hA j) (vec j)).smul (HasD.eval hδ (vec j)))).value
  have ht : A .t x = c.J * rho c (lowerClockSlope t g x) := advector_time G t d₀ g x
  have hb : A .a x = g x * (c.J * c.σ) := rfl
  have hy (i : Axis) : A (.y i) x = g x * -(c.J * c.d i) := rfl
  simp only [totalDiv, spaceDiv, hd, ht, hb, hy, D, L, direction, map_add, map_smul,
    map_sub, map_sum, smul_eq_mul, Fin.sum_univ_two]
  change _ = _ + c.J * (rho c (lowerClockSlope t g x) * fderiv ℝ δ x (vec .t) +
    g x * (c.σ * fderiv ℝ δ x (vec .a) -
      (c.d 0 * fderiv ℝ δ x (vec (.y 0)) + c.d 1 * fderiv ℝ δ x (vec (.y 1)))))
  ring

/-- The old material pairing cancels in the balance for the new
current. The only term differentiating U is the one in weighted_work.
The normal multiplier, the Z flux and its coefficient terms are
unaltered. -/
theorem current_div (q : Chart) (cut : ℝ → ℝ) (ν : ℝ)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (W : Point → Col) (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (hq : q.Valid (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let c := G.c p
    let a := lowerClockSlope t g x
    let L := direction c a (g x)
    let H := U G W t d₀ g
    let old := correctedNormal (affineLowerCurrent G W t d₀ g) (lowerFluxCorrection G W t d₀ g)
    G.FrameC1 p → Graph.ColumnC1 W p →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    totalDiv (current G W t d₀ g) x =
      totalDiv old x -
        g x * TransportFlux.paired c (W p) (f.A p) (TransportFlux.material c (G.curve W p)) +
      g x * G.compression p * defect G W t d₀ g x +
      c.J * (∑ i, (D L (f.A ∘ F) x (H i x) (H i x) -
        D L (f.A ∘ F) x (G.Y W i p) (G.Y W i p))) +
      2 * c.J * ∑ i, f.A p (H i x) (D L (H i) x) := by
  intro F p G f c a L H old hG hW hs ha
  have h := hG.smooth hW
  have hL := pull_direction c t d₀ g x ht hb hy (hg.differentiableAt (by decide))
    h0.self_of_nhds hgb
  have hF : DifferentiableAt ℝ F x := hL.diff
  obtain ⟨hr,hP⟩ := coeff_smooth q cut ν t d₀ g x hg hG
  have hA : DifferentiableAt ℝ (f.A ∘ F) x :=
    (hG.A.differentiableAt le_rfl).comp x hF
  have hsym : ∀ v w, (f.A ∘ F) x v w = (f.A ∘ F) x w v := metric_comm _
  let Y := fun i => G.Y W i ∘ F
  have hY (i : Axis) : DifferentiableAt ℝ (Y i) x := (h.Y i).comp x hF
  have hZ : DifferentiableAt ℝ (G.Z W ∘ F) x := h.Z.comp x hF
  have hH (i : Axis) : DifferentiableAt ℝ (H i) x :=
    (hr.smul (hY i)).sub ((hP i).clm_apply hZ)
  have hδ := (derivative_square (L := L) hA hsym hH).sub (derivative_square hA hsym hY)
  have hδ' : DifferentiableAt ℝ (defect G W t d₀ g) x := hδ.diff
  have hOld (j : PressureEnergy.Dir) : DifferentiableAt ℝ (old j) x := by
    have h₁ (k : PressureEnergy.Dir) : DifferentiableAt ℝ (affineLowerCurrent G W t d₀ g k) x := by
      have hk := (liftFlux_smooth (G.current W) t d₀ g x hg (hG.current hW) k).differentiableAt le_rfl
      cases k <;> exact hk
    cases j with
    | t => exact h₁ .t
    | y i => exact h₁ (.y i)
    | a =>
      exact (h₁ .a).sub
        ((lowerFluxCorrection_smooth G W t d₀ g x hg hG hW hs ha).differentiableAt le_rfl)
  have hd := defect_div G t d₀ g x old (defect G W t d₀ g) hOld hδ'
    (fun j => (liftFlux_smooth G.advector t d₀ g x hg hG.advector j).differentiableAt le_rfl)
  have hcomp := advector_div G W t d₀ g x ht hb hy hg h0 hgb hG hW
    (PressureEnergy.Solution.spacing hq cut ν)
  have hmaterial (i : Axis) :
      D L (Y i) x = g x • TransportFlux.material c (G.curve W p) i := by
    let N := dt + c.σ • db - ∑ j, c.d j • dy j
    have h₁ : D L (Y i) x = g x • D N (G.Y W i) p := by
      refine ((HasD.eval (h.Y i) (g x • N)).comp hL).value.trans ?_
      simp only [D, map_smul] <;> rfl
    rw [h₁]
    apply congrArg (g x • ·)
    simp only [D, N, map_add, map_smul, map_sub, map_sum]
    change c.D₀ (fun j => fderiv ℝ (G.Y W i) p (vec j)) = _
    simp_rw [← partial_eq (h.Y i)]
    rfl
  have hchange : D L (defect G W t d₀ g) x =
      ((∑ i, D L (f.A ∘ F) x (H i x) (H i x)) + 2 * ∑ i, f.A p (H i x) (D L (H i) x)) -
      ((∑ i, D L (f.A ∘ F) x (Y i x) (Y i x)) + 2 * ∑ i, f.A p (Y i x) (D L (Y i) x)) :=
    hδ.value
  refine hd.trans ?_
  change totalDiv old x + totalDiv (liftFlux G.advector t d₀ g) x * defect G W t d₀ g x +
    c.J * D L (defect G W t d₀ g) x = _
  rw [hcomp, hchange]
  simp only [hmaterial, map_smul, smul_eq_mul, TransportFlux.paired, Fin.sum_univ_two]
  have hYeq (i : Axis) : Y i x = c.Y (W p) i := rfl
  have hGeq (i : Axis) : G.Y W i p = c.Y (W p) i := rfl
  simp only [hYeq,hGeq]
  ring

end LowerMaterial
end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.transport
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.weighted_work
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.recover_Y
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.current_div

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.lower_mass_le_material

import MHDFourCusp.TiltedJointTopBudget
import MHDFourCusp.TiltedJointNative
import MHDFourCusp.TiltedRowTopSplit
import MHDFourCusp.TiltedRowClock
import MHDFourCusp.EntranceSignedSeparateCurl

/-!
# The signed part of the fine row on the common cut

The separate-curl estimate and the five-row identity have the same
rough, local, metric and curl terms. Cancel them before any absolute
value is taken. The same minimum derivative v is used for all words.
-/
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureRows (Axis D dy db)
open PressureEnergy (totalDiv)
open Divergence (dt)
open LowerMaterial
open Recovery.Product
open StripNorm (topWords)
open scoped ContDiff

variable (k : Cut)

def mixedSource (α : Word) (x : Point) (i : Axis) : State :=
  let d := k.q.data (k.F x)
  let z := state k.q ∘ k.F
  let R := nativeRhs k.q ∘ k.F
  let β := α.erase none
  let V := projectedLower k.q.e d (unpackValue (jet α z x)) +
    nonlinear α (valueProjection k.q.e d.V) z x
  k.g x • fixedVMap d.V (jet β (step (sideIndex i) R) x) +
    fixedVMap d.V (lowerClock k.g β (step (sideIndex i) R) x +
      lowerClock (fun y => -k.a y i) β (step none R) x) - k.a x i • V

def mixedImage (α : Word) (x : Point) : State :=
  let b := Top.c k.q (k.F x)
  let E := k.mixedSource α x;
  -(clockρ b (k.a x) • clockT b E) + clockC b (k.a x) (clockd b E)

def mixedWork (α : Word) (x : Point) :=
  2 * count α * |k.compression x| * |Top.A k.q (k.F x) (k.Z α x) (k.mixedImage α x)|

def angleLoss (K : ℝ) (x : Point) :=
  let η := ∑ i, |k.a x i|
  η^2*K^2 / (2*(1-(7/4:ℝ)*η)^2)

def smallAngle (K : ℝ) (x : Point) : Prop :=
  (∑ i, |k.a x i|) * (7*K) ≤ (1-(7/4:ℝ)*∑ i, |k.a x i|)/2

variable {k} {w : RowBounds} {x : Point} {m ε M L c P A B K C v Qp : ℝ}

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem angle_loss (ha : k.smallAngle K x) : k.angleLoss K x ≤ 1/100 := by
  let η := ∑ i, |k.a x i|
  let q := 1 - (7/4:ℝ)*η
  have hp : 0 < q := by
    have ht : η ≤ 1/4 := h.transport.slope
    unfold q
    linarith only [ht]
  have hη : 0 ≤ η := Finset.sum_nonneg fun _ _ => abs_nonneg _
  change η * (7*K) ≤ q/2 at ha
  have h₁ : 14*(η*K) ≤ q := by
    calc
      14*(η*K) = η*(7*K)*2 := by ring
      _ ≤ q := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp ha
  have h₂ := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 14)
    (mul_nonneg hη h.transport.proj₀)) h₁ 2
  change η^2*K^2 / (2*q^2) ≤ 1/100
  rw [div_le_iff₀ (by positivity : 0 < 2*q^2)]
  calc
    η^2*K^2 = (1/196:ℝ)*(14*(η*K))^2 := by ring
    _ ≤ (1/196:ℝ)*q^2 := mul_le_mul_of_nonneg_left h₂ (by norm_num)
    _ ≤ (1/50:ℝ)*q^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg q)
    _ = _ := by ring

theorem compression_pos : 0 < k.compression x := by
  obtain ⟨_,_,_,_,_,_,hp,_⟩ := h.parameters
  exact (mul_pos (mul_pos hp.compression h.positive) h.transport.positive).trans_le h.falls

/-- On a material core the negative branch vanishes by the actual
compression bound. Qp allows a noncritical upper-rate error. -/
theorem signed_fine (hg : k.Germs x) (hr : (k.row w x m ε M L P A).Regular)
    (hclock : ContDiff ℝ ∞ k.g) (ha : k.smallAngle K x) (hv : v ≤ 0)
    (hplus : k.compression x / k.q.J (k.F x) ≤ (101/100)*(-v/m) + Qp)
    (α : Word) (hα : 2 ≤ α.length) :
    k.fineWork α x ≤
      2 * count α * ((21/20)*(-v/m) + (1+k.angleLoss K x)*Qp) * k.highFlux α .t x +
        (k.mixedWork α x + (k.row w x m ε M L P A).topRestWork α) := by
  let p := k.F x
  let d := k.row w x m ε M L P A
  let a := h.transport
  have hF : ContDiff ℝ ∞ k.F := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiff_id.add ((k.t.contDiff.mul
      (hclock.sub contDiff_const)).smul contDiff_const)).add contDiff_const
  have hz : ContDiffAt ℝ ∞ (state k.q ∘ k.F) x := hr.state_smooth
  have hV : ContDiffAt ℝ ∞ (nativeValue k.q ∘ k.F) x :=
    hz.fst.prodMk (hg.smooth.graph.comp x hF.contDiffAt)
  have hW (i : Axis) : ContDiffAt ℝ ∞ (nativeSide k.q i ∘ k.F) x :=
    (sideValueMap i).contDiff.contDiffAt.comp x hz
  have hR := ValueRate.rhs_smooth hg.smooth.regular
  have hRF : ContDiffAt ℝ ∞ (ValueRate.rhs (symbols k.q.e) ∘ (state k.q ∘ k.F)) x :=
    hR.comp x hz
  have hf : ContDiffAt ℝ ∞ (valueProjection k.q.e (k.q.V p)) (state k.q p) :=
    hR.fst.sub (hR.snd.smul contDiffAt_const)
  have hL := inverse_word_diff k.t k.d₀ k.g x α (state k.q) a.tm h.positive hclock
    a.inv.self_of_nhds.2 hz
  have hH : (base k.q).Smooth (k.W α) p := hg.smooth.frame.smooth (h.column hg α)
  have hp : 0 < 1-(7/4:ℝ)*∑ i, |k.a x i| := by linarith only [h.point.slope]
  have hc : 0 ≤ -v/m := div_nonneg (neg_nonneg.mpr hv) a.weight.le
  have hpos : max 0 (k.compression x) / k.q.J p ≤ (101/100)*(-v/m) + Qp := by
    rw [max_eq_right h.compression_pos.le]
    exact hplus
  have hneg : max 0 (-k.compression x) / k.q.J p ≤ 0 := by
    rw [max_eq_left (neg_nonpos.mpr h.compression_pos.le), zero_div]
  have H := entrance_current_signed_rate_separate_curl k.q k.t k.d₀ k.g x α a.tm a.nm a.tr
    hr.clock hg.lapse hr.slope_smooth a.valid a.inv hL hg.smooth hz hH hα
    (Eventually.of_forall fun _ => hF.continuous.continuousAt)
    hV hW hRF hf K (-v/m) (101/100) Qp 0 a.proj₀ hc le_rfl h.speed
    hp ha a.proj (h.angle_loss ha) hpos hneg
  let b := Top.c k.q p
  let A₀ := Top.A k.q p
  let e := k.err α x
  let Z := k.Z α x
  let Y := k.Y α x
  let curve := (base k.q).curve (k.W α) p
  let S := (base k.q).S p
  let E := k.g x * (2*A₀ Z (Coupling.roughZ b e + k.LZ α x) +
    (∑ i, 2*A₀ (Y i) (Coupling.roughB b e i + k.LB α x i)) +
    ColumnFlux.defect curve S Z + ∑ i, ColumnFlux.defect curve S (Y i))
  have hE : E = k.roughWork α x + k.localWork α x + k.defectWork α x := by
    unfold E roughWork localWork defectWork
    dsimp only [b,e,A₀,Z,Y,curve,S,p]
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    ring
  have he := d.topRestWork_eq α
  change d.topRestWork α = 2*A₀ Z (Coupling.imageZ b (pieces (d.topRest α))) +
    ∑ i, 2*A₀ (Y i) (Coupling.imageB b (pieces (d.topRest α)) i) at he
  change totalDiv (k.highFlux α) x ≤
    2 * count α * ((21/20)*(-v/m) + ((1+k.angleLoss K x)*Qp + 0)) * k.highFlux α .t x +
    (k.mixedWork α x + (2*A₀ Z (Coupling.imageZ b (pieces (d.topRest α))) +
      ∑ i, 2*A₀ (Y i) (Coupling.imageB b (pieces (d.topRest α)) i)) + E) +
    entranceCurlWork k.q k.t k.d₀ k.g α x at H
  rw [h.equation_top hg α, ← he, hE, add_zero] at H
  change _ ≤ _ + (k.mixedWork α x + d.topRestWork α)
  linarith only [H]

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.angle_loss
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.signed_fine

import MHDFourCusp.TiltedLowerMaterialBalance
import MHDFourCusp.TiltedPackedCutComparison

/-!
# One energy on the tilted cut

The principal columns are different at the two levels. At the top we
use the corrected transverse column B. Below the top we use the transported
column U and the normal correction in the flux. At each positive order
we also keep the primal variables and the geometric column, exactly once.

The factor in the comparison below is applied to the square of the
packed norm. It does not multiply any signed rate.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Filter Topology
open PressureEnergy (Graph Flux)
open PressureRows (Chart Eigen Axis D dy clockChange)
open Recovery.Product
open StripNorm (topWords testedCost)
open Divergence (dt)
open scoped ContDiff

structure Cut where
  q : Chart
  t : Point →L[ℝ] ℝ
  d₀ : Point
  g : Point → ℝ
  cut : ℝ → ℝ
  ν : ℝ
  N : ℕ

namespace Cut
variable (k : Cut)

def F := affineClock k.t k.d₀ k.g
def W := entranceWordColumn k.q k.t k.d₀ k.g
def G := PressureEnergy.Solution.graph k.q k.cut k.ν
def a := lowerClockSlope k.t k.g

def lowFlux (α : Word) : Flux := LowerMaterial.current k.G (k.W α) k.t k.d₀ k.g
def highFlux (α : Word) : Flux := affineColumnCurrent k.q (k.W α) k.t k.d₀ k.g
def companion := affineWordCompanion k.q k.t k.d₀ k.g
def geomFlux (α : Word) : Flux := affineGeometricCurrent k.q (k.W α) k.t k.d₀ k.g

def metricCost (M L : ℝ) := 8 + 12*(L^2*M)
def cost (M L : ℝ) := 16 * testedCost M L * metricCost M L

def density (m : ℝ) (x : Point) : ℝ :=
  (∑ α ∈ Hierarchy.lower k.N, m^(2*power α) * k.lowFlux α .t x) +
  (∑ α ∈ topWords Index k.N, m^(2*power α) * k.highFlux α .t x) +
  (∑ α ∈ Hierarchy.positive k.N, m^(2*power α) * k.companion α x)

structure AtPoint (k : Cut) (ε M L : ℝ) (x : Point) : Prop where
  test : ∃ (e : Eigen) (K : Set Q), k.q.e = e.scaled ε ∧
    StripNorm.UniformTest (symbols e) Top.form K M L ∧
    LowerMatrix.normalized ε (state k.q (k.F x)) ∈ K
  positive : 0 < ε
  clock : k.t dt = 1
  valid : ∀ᶠ y in 𝓝 x, k.q.Valid (k.F y)
  inverse : ∀ᶠ y in 𝓝 x, k.g y ≠ 0 ∧ k.g (clockChange k.t dt k.g y) = k.g y
  smooth : ContDiffAt ℝ ∞ (state k.q ∘ k.F) x
  spacing : k.q.J (k.F x) ≤ 1
  speed : ∀ i : Axis, PressureEnergy.axis (k.q.U (k.F x)) i.succ ≤ 7/4
  drift : ∀ i : Axis, |k.G.d i (k.F x)| ≤ (7/4 : ℝ)
  slope : ∑ i, |k.a x i| ≤ (1/4 : ℝ)
  multiplier : let p := k.F x; let f := k.G.fields
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2

variable {k} {ε M L : ℝ} {x : Point}

theorem cost_one (hM : 1 ≤ M) (hL : 1 ≤ L) : 1 ≤ cost M L := by
  have hR : 1 ≤ metricCost M L := by
    unfold metricCost
    linarith only [mul_nonneg (sq_nonneg L) (zero_le_one.trans hM)]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (StripNorm.testedCost_one hM hL)) hR

namespace AtPoint
variable (h : k.AtPoint ε M L x)
include h

theorem clock_bound : (7/4 : ℝ) * ∑ i, |k.a x i| ≤ 1 := by
  linarith only [h.slope]

theorem lower_nonneg (α : Word) : 0 ≤ k.lowFlux α .t x := by
  let p := k.F x
  let f := k.G.fields
  have hv : k.q.Valid p := h.valid.self_of_nhds
  have hz : 0 ≤ f.A p (k.G.Z (k.W α) p) (k.G.Z (k.W α) p) :=
    ConeSpeed.metric_nonneg hv.ambient _
  have hy : 0 ≤ LowerMaterial.square (f.A ∘ k.F)
      (LowerMaterial.U k.G (k.W α) k.t k.d₀ k.g) x :=
    Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hv.ambient _
  unfold lowFlux
  rw [LowerMaterial.current_time]
  exact mul_nonneg hv.positive.le
    ((add_nonneg (mul_nonneg (by norm_num) hz) (mul_nonneg (by norm_num) hy)).trans
      (LowerMaterial.mass_coercive k.G (k.W α) k.t k.d₀ k.g x hv.ambient h.multiplier
        h.speed h.drift h.slope))

theorem top_nonneg (α : Word) : 0 ≤ k.highFlux α .t x :=
  affineColumnCurrent_time_nonneg k.q (k.W α) k.t k.d₀ k.g x
    h.valid.self_of_nhds h.speed h.clock_bound

theorem companion_nonneg (α : Word) : 0 ≤ k.companion α x := by
  have hv := h.valid.self_of_nhds
  have hZ (z : State) : 0 ≤ clockMass k.q (k.F x) (k.a x) z :=
    (mul_nonneg (sub_nonneg.mpr h.clock_bound) (sq_nonneg _)).trans
      (clockMass_lower k.q (k.F x) hv (k.a x) z h.speed)
  unfold companion affineWordCompanion
  dsimp only
  rw [affineGeometricCurrent_time]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (add_nonneg (hZ _) (Finset.sum_nonneg fun _ _ => hZ _))

theorem density_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ k.density m x :=
  add_nonneg (add_nonneg
    (Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hm _) (h.lower_nonneg α))
    (Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hm _) (h.top_nonneg α)))
    (Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hm _) (h.companion_nonneg α))

private theorem comparison (α : Word) (U V : ℝ)
    (hC : (1/16 : ℝ)*pulledScaledRaw k.q k.F ε k.N α x ≤
      testedCost M L * (k.companion α x + V)) (hV : V ≤ metricCost M L * U) :
    pulledScaledRaw k.q k.F ε k.N α x ≤ cost M L * (U + k.companion α x) := by
  obtain ⟨_,_,_,hT,_⟩ := h.test
  have hR : 1 ≤ metricCost M L := by
    unfold metricCost
    linarith only [mul_nonneg (sq_nonneg L) (zero_le_one.trans hT.major)]
  have hA := le_mul_of_one_le_left (h.companion_nonneg α) hR
  have hB := mul_le_mul_of_nonneg_left (add_le_add hA hV)
    (zero_le_one.trans (StripNorm.testedCost_one hT.major hT.metric))
  unfold cost
  linarith only [hC,hB]

theorem lower (α : Word) (hα : α ∈ Hierarchy.lower k.N) :
    pulledScaledRaw k.q k.F ε k.N α x ≤
      cost M L * (k.lowFlux α .t x + k.companion α x) := by
  obtain ⟨e,K,heq,hT,hK⟩ := h.test
  let p := k.F x
  have hv : k.q.Valid p := h.valid.self_of_nhds
  refine h.comparison α _ (affineLowerCurrent k.G (k.W α) k.t k.d₀ k.g .t x)
    (entrance_lower_state_geometry_density_reverse k.q k.t k.d₀ k.g
      k.cut k.ν x α k.N h.positive heq hT hK (Hierarchy.below hα) h.clock h.spacing
      h.valid h.inverse h.smooth h.speed h.slope h.drift h.multiplier) ?_
  have hP := entrance_lower_projection h.positive heq hT hK hv.positive.le h.spacing
  have hY := LowerMaterial.lower_mass_le_material k.G (k.W α) k.t k.d₀ k.g x
    _ hv.ambient h.multiplier h.speed h.drift h.slope (hP _)
  rw [Real.sq_sqrt (mul_nonneg (sq_nonneg _) (zero_le_one.trans hT.major))] at hY
  unfold lowFlux
  rw [affineLowerCurrent_time, LowerMaterial.current_time, mul_left_comm (metricCost M L)]
  exact mul_le_mul_of_nonneg_left hY hv.positive.le

theorem top (α : Word) (hα : α ∈ topWords Index k.N) :
    pulledScaledRaw k.q k.F ε k.N α x ≤
      cost M L * (k.highFlux α .t x + k.companion α x) := by
  obtain ⟨e,K,heq,hT,hK⟩ := h.test
  have hU := h.top_nonneg α
  refine h.comparison α _ (k.highFlux α .t x) ?_ ?_
  · have hRaw : 0 ≤ pulledScaledRaw k.q k.F ε k.N α x :=
      (StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ h.valid.self_of_nhds.positive.le)
    have hκ : (1/16 : ℝ) ≤ 1-(7/4 : ℝ)*∑ i, |k.a x i| := by linarith only [h.slope]
    exact (mul_le_mul_of_nonneg_right hκ hRaw).trans
      (entrance_top_state_geometry_density_reverse k.q k.t k.d₀ k.g x α k.N h.positive
        heq hT hK (StripNorm.mem_topWords.mp hα) h.clock h.spacing h.valid h.inverse
        h.smooth h.speed h.clock_bound)
  · refine le_mul_of_one_le_left hU ?_
    unfold metricCost
    linarith only [mul_nonneg (sq_nonneg L) (zero_le_one.trans hT.major)]

/-- No lower bound on the spacing enters this comparison. -/
theorem packed {m : ℝ} (hm : 0 ≤ m) :
    (pulledScaledSize k.q k.F ε k.N m x)^2 ≤ cost M L * k.density m x := by
  have hP : 0 ≤ pulledScaledDensity k.q k.F ε k.N m x :=
    Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hm _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ h.valid.self_of_nhds.positive.le))
  rw [pulledScaledSize,Real.sq_sqrt hP]
  unfold pulledScaledDensity density Hierarchy.positive
  rw [Finset.sum_union (Hierarchy.separate k.N), Finset.sum_union (Hierarchy.separate k.N),
    add_add_add_comm, mul_add]
  apply add_le_add
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα => ?_
    rw [← mul_add, mul_left_comm (cost M L)]
    exact mul_le_mul_of_nonneg_left (h.lower α hα) (Real.rpow_nonneg hm _)
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα => ?_
    rw [← mul_add, mul_left_comm (cost M L)]
    exact mul_le_mul_of_nonneg_left (h.top α hα) (Real.rpow_nonneg hm _)

end AtPoint
end Cut
end MHDFourCusp.MHD.PressureWord.Top.Joint

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.AtPoint.packed

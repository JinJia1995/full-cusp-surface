import MHDFourCusp.TiltedMaterialBudget
import MHDFourCusp.TiltedJointContinuity

/-!
# Summation of the material background

The transport of both Y columns and the J-weighted Q₀ term use the
same sum of transverse loads. Each load already contains its word
weight. We sum it once, after the longitudinal and transverse spatial
derivatives have been estimated on the actual entrance words.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureEnergy (Graph Fields)
open PressureRows (Eigen)
open Recovery.Product
open LowerMaterial

variable (k : Cut)

def loads (m : ℝ) (x : Point) :=
  ∑ α ∈ Hierarchy.lower k.N, totalLoad k.G (k.W α) (k.F x) (k.g x) (m ^ power α)

def backgroundCost (A P B K H ε E : ℝ) :=
  (Hierarchy.lower k.N).card * (entranceCrossCost A P B + materialCost A P B K H (k.ν*ε)) +
    materialLoadCost A P * E

structure BackgroundData (k : Cut) (x : Point) (ε c M L A P H R D : ℝ) : Prop where
  separate : ∃ (e : Eigen) (U : Set Q), k.q.e = e.scaled ε ∧
    StripNorm.UniformTest (symbols e) Top.form U M L ∧
    LowerMatrix.normalized ε (state k.q (k.F x)) ∈ U ∧ LowerMatrix.Separation e U R
  metric : MetricDerivative k.G (k.F x) H
  correction : CorrectionBounds k.G k.t k.d₀ k.g x D
  height : normalThreshold L A P H R D ≤ c * (k.ν * ε)

private theorem combine {I : Finset Word} (u b n r X Y : Word → ℝ) {g d μ S A P E B : ℝ}
    (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hX : (∑ α ∈ I, (u α)^2 * |X α|) ≤ (I.card : ℝ) * A * μ * S^2)
    (hY : (∑ α ∈ I, Y α) ≤ E * μ * S)
    (h : ∀ α ∈ I, (u α)^2 * |b α - X α| ≤
      (u α)^2 * ((g*n α + d*r α)/8) + μ * (B*S^2) + P*S*Y α) :
    (∑ α ∈ I, (u α)^2 * b α) ≤
      (g * (∑ α ∈ I, (u α)^2 * n α) + d * (∑ α ∈ I, (u α)^2 * r α)) / 8 +
      μ * ((I.card : ℝ)*(A+B)+P*E) * S^2 := by
  have hw (α : Word) (ha : α ∈ I) :
      (u α)^2 * b α ≤ (u α)^2 * |X α| +
        ((g * ((u α)^2 * n α) + d * ((u α)^2 * r α))/8 + μ * (B*S^2) + P*S*Y α) := by
    have hv : b α ≤ |X α| + |b α-X α| := by
      linarith only [le_abs_self (X α), le_abs_self (b α-X α)]
    linarith only [h α ha, mul_le_mul_of_nonneg_left hv (sq_nonneg (u α))]
  have hh := Finset.sum_le_sum hw
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hh
  linarith only [hh,hX,mul_le_mul_of_nonneg_left hY (mul_nonneg hP hS)]

variable {k} {x : Point} {m ε M L c P A B K C H R D E : ℝ}

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem central :
    0 < c ∧ 0 < k.ν*ε ∧ k.G.fields.m' (k.F x) = k.ν*ε / ε := by
  obtain ⟨_,_,_,_,v,_,hp,hν,hcut,hx⟩ := h.parameters
  have he : k.ν*ε = v := by rw [hν, div_mul_cancel₀ _ h.transport.positive.ne']
  have hν' : k.G.fields.ν = v/ε := hν
  rw [he,Fields.m',hν',show k.G.fields.cut = k.cut from rfl,hcut.central _ hx,mul_one]
  exact ⟨hp.compression,hp.strength,rfl⟩

theorem background (a : k.BackgroundData x ε c M L A P H R D)
    (hw : ∀ α ∈ Hierarchy.lower k.N, Graph.ColumnC1 (k.W α) (k.F x))
    (he : k.loads m x ≤ E * spatialLoss m * k.packed ε m x) :
    k.transportPaid m ε (k.backgroundCost A P B K H ε E) x := by
  let d := h.transport
  obtain ⟨e,U,hu,ht,hc,hsep⟩ := a.separate
  obtain ⟨hκ,hν,hm⟩ := h.central
  have hp := zero_le_one.trans d.coeff.one
  have ha := (norm_nonneg (k.G.fields.A (k.F x))).trans d.metric
  have hc₀ : 0 ≤ materialLoadCost A P := by
    unfold materialLoadCost qLoadCost loadCost uCost pCost zCost yCost
    positivity
  have hS : 0 ≤ k.packed ε m x := Real.sqrt_nonneg _
  let X := fun α => spatialCross k.G (k.W α) k.t k.d₀ k.g x
  let Y := fun α => totalLoad k.G (k.W α) (k.F x) (k.g x) (m ^ power α)
  refine combine (I := Hierarchy.lower k.N) (fun α => m ^ power α) (k.back x)
    (fun α => k.normalSquare α x) (fun α => k.rawMass α x) X Y
    (g := k.strength x) (d := k.compression x) (B := materialCost A P B K H (k.ν*ε))
    hc₀ hS (d.spatial_sum k.N h.speed h.amplitude) he ?_
  exact fun α hα => d.background_paid α k.N hα hu ht hc hsep hκ hν h.positive h.falls
    a.height a.metric a.correction h.speed h.point.multiplier h.amplitude hm (hw α hα)

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.background

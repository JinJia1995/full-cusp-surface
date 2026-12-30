import MHDFourCusp.TiltedJointDamping
import MHDFourCusp.TiltedJointPlan
import MHDFourCusp.TiltedJointSpatialEntry
import MHDFourCusp.TiltedLowerSignedCore
import MHDFourCusp.TiltedRowBudget

/-!
# The lower currents in the joint energy

The time component contains J. The compression term and the normal
square do not. We compare the old word mass with the new one before
using the lower equation, without dividing the whole energy by J.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureRows (Chart Axis D Eigen dy db clockChange)
open PressureEnergy (Graph Fields totalDiv)
open Recovery.Product
open Divergence (dt)
open LowerMaterial (TransportData background fullRow nativeRow curlRow rowRemainder)
open scoped ContDiff

variable (k : Cut)

def compression (x : Point) := -D dt (k.q.J ∘ k.F) x

def squareSum (m : ℝ) (H : Word → ℝ) :=
  ∑ α ∈ Hierarchy.lower k.N, (m ^ power α)^2 * H α

def unweightedMass (m : ℝ) (x : Point) :=
  k.squareSum m fun α => LowerMaterial.mass k.G (k.W α) k.t k.d₀ k.g x

def normalMass (m : ℝ) (x : Point) :=
  k.G.fields.lowerNormalSum (k.F x) (k.a x) (Hierarchy.lower k.N) (fun α => m ^ power α)
    (fun α => k.G.Z (k.W α) (k.F x))

def normalGain (m : ℝ) (x : Point) :=
  k.g x * k.G.fields.m' (k.F x) * k.normalMass m x

def spacingGain (m : ℝ) (x : Point) :=
  k.compression x * k.unweightedMass m x

def packed (ε m : ℝ) (x : Point) := pulledScaledSize k.q k.F ε k.N m x

def back (x : Point) (α : Word) := background k.G (k.W α) k.t k.d₀ k.g x

def ordinary (x : Point) (α : Word) := nativeRow k.G (k.W α) (k.F x) (k.a x) (k.g x)

def curl (x : Point) (α : Word) := curlRow k.G (k.W α) (k.F x) (k.a x) (k.g x)

def remaining (x : Point) (α : Word) :=
  k.back x α + rowRemainder k.G (k.W α) (k.F x) (k.a x) (k.g x)

/-- The unsummed identity in physical pressure units. -/
def Law (x : Point) : Prop :=
  let p := k.F x
  let f := k.G.fields
  let R := Ring.inverse (f.lowerClockMatrix p (k.a x))
  ∀ α ∈ Hierarchy.lower k.N, let V := f.M p (k.G.Z (k.W α) p)
    totalDiv (k.lowFlux α) x + (k.g x * f.m' p) * f.A p V (R V) +
      k.compression x * LowerMaterial.mass k.G (k.W α) k.t k.d₀ k.g x =
    k.back x α + fullRow k.G (k.W α) p (k.a x) (k.g x)

def inputCost (P M L : ℝ) :=
  Fields.endpointCost (Hierarchy.lower k.N) (coefficientCost P M L) 0

/-- C bounds the squared image inputs before the final M.
The transport constants B and K also enter the transverse work. -/
structure Core (k : Cut) (x : Point) (m ε M L c P A B K C : ℝ) : Prop where
  transport : TransportData k.q k.t k.d₀ k.g k.cut k.ν x m ε P A B K
  test : ∃ (e : Eigen) (U : Set Q), k.q.e = e.scaled ε ∧
    StripNorm.UniformTest (symbols e) Top.form U M L ∧
    LowerMatrix.normalized ε (state k.q (k.F x)) ∈ U
  positive : 0 < k.g x
  falls : c*k.g x*ε ≤ k.compression x
  speed : ∀ i : Axis, PressureEnergy.axis (k.q.U (k.F x)) i.succ ≤ 7/4
  axes : ∀ j, PressureEnergy.axis (k.q.U (k.F x)) j ≤ 2
  tilt : ∀ i, |k.G.fields.K (k.F x) i| ≤ 1
  kernel : ∃ z, z ≠ 0 ∧ k.G.fields.M (k.F x) z = 0
  parameters : ∃ G₀ L₀ H₀ Λ ν₀ Δ : ℝ,
    LowerMatrix.Plan G₀ L₀ H₀ c
      (LowerMatrix.jointThreshold Λ A (k.inputCost P M L) C (metricCost M L)) ν₀ Δ ∧
    k.ν = ν₀/ε ∧ LowerMatrix.Profile k.cut (Δ*ε^2) ∧ |k.F x (some 0)| ≤ Δ*ε^2

variable {k} {x : Point} {m ε M L c P A B K C : ℝ}

theorem remaining_eq (k : Cut) (x : Point) (m : ℝ) :
    k.squareSum m (k.remaining x) =
      k.squareSum m (k.back x) + k.squareSum m (k.ordinary x) - k.squareSum m (k.curl x) := by
  simp only [squareSum,remaining,LowerMaterial.rowRemainder_eq,ordinary,curl,mul_add,mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, add_sub_assoc]

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem point : k.AtPoint ε M L x := by
  let d := h.transport
  refine ⟨h.test,d.positive,d.tm,d.valid,d.inv,d.smooth.self_of_nhds,d.upper,
    h.speed,d.drift,d.slope,?_⟩
  obtain ⟨_,_,_,_,v,Δ,hp,hν,hcut,_⟩ := h.parameters
  obtain ⟨z,hz,he⟩ := h.kernel
  have hν' : k.G.fields.ν = v/ε := hν
  dsimp only
  rw [Fields.m,hν']
  exact PressureEnergy.small_cutoff d.frame.state h.axes h.tilt hz he
    (div_pos hp.strength d.positive).le (hcut.bound _) (hp.scale_small d.positive d.small)

theorem amplitude : |k.G.fields.m (k.F x)| ≤ 1 := by
  obtain ⟨_,_,_,_,v,Δ,hp,hν,hcut,_⟩ := h.parameters
  have hδ : 2*v*Δ ≤ 1 := by linarith only [hp.tiny]
  exact (hp.multiplier_amplitude k.G.fields (k.F x) h.transport.positive hν hcut hδ).trans
    ((one_mul ε).le.trans h.transport.small)

theorem row_price :
    0 < k.G.fields.m' (k.F x) ∧ ∀ D₀ : ℝ, 0 ≤ D₀ → D₀ ≤ C →
      6*‖k.G.fields.A (k.F x)‖*D₀*metricCost M L ≤
        (1/8 : ℝ)*(1/8)*c*ε*k.G.fields.m' (k.F x) := by
  obtain ⟨_,_,_,_,_,_,hp,hν,hcut,hx⟩ := h.parameters
  obtain ⟨_,_,_,hTest,_⟩ := h.test
  have hM : 0 ≤ M := zero_le_one.trans hTest.major
  exact hp.row_eighth k.G.fields (k.F x) h.transport.positive hν hcut hx
    h.transport.metric (by unfold metricCost; positivity)

theorem mass :
    0 ≤ k.unweightedMass m x ∧
    lowerWordMass k.q k.t k.d₀ k.g k.cut k.ν x k.N m ≤
      metricCost M L * k.unweightedMass m x ∧
    k.squareSum m (fun α => k.lowFlux α .t x) = k.q.J (k.F x) * k.unweightedMass m x := by
  obtain ⟨_,_,he,hTest,hU⟩ := h.test
  let d := h.transport
  exact LowerMaterial.entrance_mass_sum k.q k.t k.d₀ k.g k.cut k.ν x k.N m d.positive
    he hTest hU (d.weight.le.trans d.spacing) d.upper d.frame.state h.point.multiplier
    h.speed d.drift d.slope

theorem gains : 0 ≤ k.normalGain m x ∧ 0 ≤ k.spacingGain m x := by
  let d := h.transport
  let f := k.G.fields
  let p := k.F x
  let a := k.a x
  let R := Ring.inverse (f.lowerClockMatrix p a)
  have hQ (z : State) : 0 ≤ f.A p z (R z) :=
    (mul_nonneg (by norm_num) (ConeSpeed.metric_nonneg d.frame.state z)).trans
      (f.lowerClockInverse_damping p a d.frame.state h.speed d.slope R
        (fun y => (f.lowerClockMatrix_ringInverse p a d.frame.state h.speed d.slope y).2) z)
  have hN : 0 ≤ k.normalMass m x :=
    Finset.sum_nonneg fun α _ => mul_nonneg (sq_nonneg _) (hQ _)
  obtain ⟨_,_,_,_,_,_,hp,_⟩ := h.parameters
  have hr := (mul_pos (mul_pos hp.compression h.positive) d.positive).le.trans h.falls
  exact ⟨mul_nonneg (mul_pos h.positive h.row_price.1).le hN, mul_nonneg hr h.mass.1⟩

theorem signed_lower (hlaw : k.Law x) :
    work (Hierarchy.lower k.N) k.lowFlux m x +
        k.normalGain m x / 2 + k.spacingGain m x / 2 ≤
      k.squareSum m (k.remaining x) + (c*k.g x*ε/2) * (k.packed ε m x)^2 := by
  obtain ⟨_,_,he,hTest,hU⟩ := h.test
  obtain ⟨_,_,_,_,_,_,hp,hν,hcut,hx⟩ := h.parameters
  let d := h.transport
  have H := (LowerMaterial.entrance_signed_core k.q k.t k.d₀ k.g k.cut k.ν x k.N m
    (k.back x) d.positive d.small he hTest hU h.positive h.falls d.tm d.valid d.inv
    d.smooth.self_of_nhds d.coeff hν hcut hp.coefficient_plan d.weight d.spacing d.upper hx
    d.frame.state h.axes h.tilt h.kernel h.speed d.drift d.slope d.metric hlaw).2
  have hw : work (Hierarchy.lower k.N) k.lowFlux m x =
      k.squareSum m (fun α => totalDiv (k.lowFlux α) x) := by
    simp only [work,squareSum,sq_weight d.weight.le]
  rw [hw,normalGain,spacingGain,← div_mul_eq_mul_div,← div_mul_eq_mul_div (k.compression x)]
  exact H

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.signed_lower
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.gains

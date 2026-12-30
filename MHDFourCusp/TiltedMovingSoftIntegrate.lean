import MHDFourCusp.TiltedMovingSoftFaces
import MHDFourCusp.TiltedMovingSoftUncut

/-!
# Passing from the signed interior term to the uncut mass on a time slice
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open MeasureTheory
open Higher (density_nonneg)

variable {k : Cut} {b : Box} {n : ℕ} {s w v p ε E D : ℝ}

def RawMass (k : Cut) (b : Box) (ε : ℝ) (n : ℕ) (p s D : ℝ) : Prop :=
  let f := fun z : Cell b => plainDensity k.q k.F ε n p (event s z)
  Integrable f (Cusp.Cell.cellVolume b.lo b.hi) ∧
    (∫ z : Cell b, f z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ D

theorem Regular.lower_joint_bulk (h : k.Regular b) (hn : n+1 ≤ k.N) (w v : ℝ) :
    b.Joint (k.lowerBulk n w v) := by
  obtain ⟨hl,ha⟩ := h.lower_subset hn
  exact (signed_joint hl w v).add (signed_joint ha w v)

theorem Regular.lower_mass_bound (h : k.Regular b) (hn : n+1 ≤ k.N)
    (hs : s ∈ Icc b.start b.stop) (hp : 0 ≤ p)
    (hj : ∀ z ∈ Icc b.lo b.hi, 0 ≤ k.q.J (k.F (event s z)))
    (hw : ∀ z ∈ Icc b.lo b.hi, b.weight z ≤ 1)
    (hE : 0 ≤ E) (prev : k.RawMass b ε (n+1) p s D)
    (hbulk : ∀ z ∈ Icc b.lo b.hi, k.lowerBulk n w v (event s z) ≤
      E * plainDensity k.q k.F ε (n+1) p (event s z)) :
    b.mass (k.lowerBulk n w v) s ≤ E * D := by
  let ν := Cusp.Cell.cellVolume b.lo b.hi
  let f := fun z : Cell b => plainDensity k.q k.F ε (n+1) p (event s z)
  let g := fun z => b.weight z * k.lowerBulk n w v (event s z)
  have hi : Integrable (fun z : Cell b => g z.val) ν :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      ((h.lower_joint_bulk hn w v).integrable hs)
  have hi' : Integrable f ν := prev.1
  have le (z : Cell b) : g z.val ≤ E * f z := by
    refine (mul_le_mul_of_nonneg_left (hbulk z z.property) (sq_nonneg _)).trans ?_
    exact mul_le_of_le_one_left (mul_nonneg hE (density_nonneg hp (hj z z.property)))
      (hw z z.property)
  have eq : (∫ z : Cell b, g z.val ∂ν) = b.mass (k.lowerBulk n w v) s :=
    integral_subtype_comap measurableSet_Icc g
  have hh := integral_mono hi (hi'.const_mul E) le
  rw [eq,integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left prev.2 hE)

theorem RawMass.increase {D' : ℝ} (h : k.RawMass b ε n p s D) (le : D ≤ D') :
    k.RawMass b ε n p s D' := ⟨h.1,h.2.trans le⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Regular.lower_joint_bulk
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Regular.lower_mass_bound
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.RawMass.increase

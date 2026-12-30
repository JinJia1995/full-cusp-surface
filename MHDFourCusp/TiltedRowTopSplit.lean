import MHDFourCusp.TiltedRowData
import MHDFourCusp.EntranceFineSourceSplit
import MHDFourCusp.EntranceSpatialOffTime

/-!
# The tested remainder of the top state current

The clock singleton has already given its signed compression. Keep
the derivative of its remaining coefficients. In every other column
separate the physical spatial input before treating the time input.
All six resulting terms use the same two physical test columns.
-/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology Set
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

def topTest (α : Word) : TestBlock :=
  let b := c d.q d.p
  let v := d.W α d.p
  (b.Z v, Corrected.B b v)

def topState (α : Word) : ℝ :=
  let V := d.topTest α
  let A₀ := A d.q d.p
  A₀ V.1 V.1 + ∑ i, A₀ (V.2 i) (V.2 i)

def statePair (A₀ : LocalEnergy.Form State) (V : TestBlock) : TestBlock →ₗ[ℝ] ℝ where
  toFun Y := 2*A₀ V.1 Y.1 + ∑ i, 2*A₀ (V.2 i) (Y.2 i)
  map_add' X Y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' r X := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,smul_eq_mul,
      RingHom.id_apply,Fin.sum_univ_two]
    ring

def topPair (α : Word) : TestBlock →ₗ[ℝ] ℝ := statePair (A d.q d.p) (d.topTest α)
def topMap : Rows →L[ℝ] TestBlock := fineTestMap (c d.q d.p)
def topOperator := entrancePressureOperator d.q d.t d.d₀ d.g
def spatialLetters := Finset.univ.erase (none : Index)
def spatialInput (α : Word) (i : Index) :=
  spatialMask (jet (α.erase i) (gradient d.z) d.x)
def spatialColumn (α : Word) (i : Index) :=
  α.count i • step i (operator d.q.e ∘ d.z) d.x (d.spatialInput α i)

def timeRemainder (α : Word) : Block :=
  let w := jet α d.z d.x
  let a := lowerClockSlope d.t d.g
  d.J • step none (fun y => actualTimeSlope d.q.e (d.z y) (d.g y) (a y) w) d.x +
    step none (fun y => actualTimeFine d.q.e (atSpacing (d.z y) 0) (d.g y) (a y) w) d.x

def topRest (α : Word) : Block :=
  d.g d.x • fine (withoutTimeSingleton d.q d.t d.d₀ d.g d.x α) +
    (-(α.count none : ℝ)*d.g d.x) • d.timeRemainder α

def topRestWork (α : Word) : ℝ :=
  d.topPair α (frozenFineCLM (c d.q d.p) (d.topRest α))

theorem topRestWork_eq (α : Word) :
    let p := d.p
    let b := c d.q p
    let H := d.W α
    let Z := (base d.q).Z H p
    let B := Corrected.B b (H p)
    let A₀ := A d.q p
    d.topRestWork α = 2*A₀ Z (Coupling.imageZ b (pieces (d.topRest α))) +
      ∑ i, 2*A₀ (B i) (Coupling.imageB b (pieces (d.topRest α)) i) := by
  intro p b H Z B A₀
  have he (y : Block) : frozenFineCLM b y = (Coupling.imageZ b (pieces y),
      fun i => Coupling.imageB b (pieces y) i) := by
    exact frozenFineCLM_apply b (0,y,0)
  change d.topPair α (frozenFineCLM b (d.topRest α)) = _
  rw [he]
  rfl

def topEndpoint (α : Word) :=
  d.g d.x • d.topMap (jet α (forcing d.q.e ∘ d.z) d.x -
    jet α d.topOperator d.x (gradient d.z d.x))

def topInterior (α : Word) :=
  d.topMap (-(d.g d.x • interior 2 α d.topOperator (gradient d.z) d.x))

def topCentral (α : Word) :=
  d.topMap (d.g d.x • (α.count none • step none d.topOperator d.x (d.spatialInput α none)))

def topSpatial (α : Word) :=
  d.g d.x • d.topMap (-(∑ i ∈ spatialLetters, d.spatialColumn α i))

def topOffTime (α : Word) :=
  let sp := d.spatialColumn α none + ∑ i ∈ spatialLetters, d.spatialColumn α i
  d.g d.x • d.topMap (sp - clockOther α d.topOperator d.z d.x)

def topTime (α : Word) :=
  d.g d.x • (-(α.count none : ℝ) • frozenFineCLM (c d.q d.p) (d.timeRemainder α))

theorem top_split (h : d.Regular) (α : Word) :
    d.topRestWork α =
      d.topPair α (d.topEndpoint α) + d.topPair α (d.topInterior α) -
      d.topPair α (d.topCentral α) + d.topPair α (d.topSpatial α) +
      d.topPair α (d.topOffTime α) + d.topPair α (d.topTime α) := by
  let b := c d.q d.p
  let L := frozenFineCLM b
  have hc : d.topCentral α = d.g d.x • d.topMap (d.spatialColumn α none) := by
    have hs := entrance_spatial_only_step d.q d.t d.d₀ d.g d.x none (d.spatialInput α none)
      (by simp [spatialInput,spatialMask]) h.smooth h.state_smooth h.clock_smooth
      h.lapse.ne' h.slope_smooth
    unfold topCentral topOperator
    rw [hs,map_smul]
    rfl
  have ht : (-(α.count none : ℝ)*d.g d.x) • L (d.timeRemainder α) = d.topTime α := by
    rw [mul_comm,mul_smul]
    rfl
  have he : L (d.topRest α) = d.topEndpoint α + d.topInterior α - d.topCentral α +
      d.topSpatial α + d.topOffTime α + d.topTime α := by
    rw [topRest,map_add,map_smul,map_smul,ht,hc]
    apply congrArg (· + d.topTime α)
    let R := jet α (forcing d.q.e ∘ d.z) d.x - jet α d.topOperator d.x (gradient d.z d.x)
    let V := interior 2 α d.topOperator (gradient d.z) d.x
    let Y := clockOther α d.topOperator d.z d.x
    let C := d.spatialColumn α none
    let T := ∑ i ∈ spatialLetters, d.spatialColumn α i
    change d.g d.x • d.topMap (R-Y-V) =
      d.g d.x • d.topMap R + d.topMap (-(d.g d.x • V)) - d.g d.x • d.topMap C +
        d.g d.x • d.topMap (-T) + d.g d.x • d.topMap (C+T-Y)
    simp only [map_sub,map_smul,map_add,map_neg,smul_neg,smul_sub,smul_add]
    abel
  change d.topPair α (L (d.topRest α)) = _
  rw [he]
  simp only [map_add,map_sub]

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_split
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.topRestWork_eq

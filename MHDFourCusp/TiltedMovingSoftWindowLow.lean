import MHDFourCusp.TiltedMovingSoftStep
import MHDFourCusp.TiltedMovingSoftPoint
import MHDFourCusp.TiltedMovingSoftFirst

/-!
# Recovering the normalized low jets from a single previous mass on any cell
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
open MaterialShrink (energyUnits normalUnits smooth_on_slice energyUnits_lower normalUnits_upper)
open PressureEnergy (Space)
open MeasureTheory

def EntryLow (k : Cut) (b : Box) (ε B : ℝ) : Prop :=
  ∀ z : Cell b, ∀ β : Word, β.length ≤ 13 → ‖jet β (k.normalizedTrace ε) (event b.start z)‖ ≤ B

def NearCell (k : Cut) (b : Box) : Prop :=
  ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b,
    ∀ᶠ y in 𝓝 (event s z), ContDiffAt ℝ ∞ (state k.q ∘ k.F) y

def CellSize (b : Box) (a d : Space) (ε Δ P : ℝ) : Prop :=
  Icc b.lo b.hi ⊆ Icc a d ∧ (∀ i, b.lo i < b.hi i) ∧
    Δ*ε^2 ≤ b.hi 0 - b.lo 0 ∧ P ≤ (b.hi 1 - b.lo 1)*(b.hi 2 - b.lo 2)

theorem low_from_next (a d : Space) (E H κ Δ P B : ℝ)
    (hH : 0 ≤ H) (hκ : 0 < κ) (hd : 0 < Δ) (hp : 0 < P) (hB : 0 ≤ B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {N n : ℕ} {k : Cut} {b : Box} {μ : ℝ → ℝ},
      let w := lowerScale N n (μ b.start) μ
      let p := lowerScale N (n+1) (μ b.start) μ
      5 ≤ n → n+1 ≤ N → CellSize b a d ε Δ P → Time.Clock μ b.start b.stop (κ*ε) →
      μ b.start ≤ H*ε^51 → k.EntryLow b ε B → k.NearCell b →
      (∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, k.q.J (k.F (event s z)) ∈ Icc (μ s) 1) →
      (∀ s ∈ Icc b.start b.stop, k.RawMass b ε (n+1) (p s) s E) →
      ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b,
        (k.restrictOrder (n+1)).LowAt (event s z) (w s) ε (B+1) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    Higher.next_window (F := Q) a d (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j) E H κ Δ P B
      hH hκ hd hp hB] with ε he win
  intro N n k b μ w p hn hN size clock cap initial near hJ prev s hs z β _ len
  let f := state k.q ∘ k.F
  let L := Cartesian.spatial 2
  have hcap : μ b.start ≤ H*ε^50 := cap.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.1.le he.2.le (by decide)) hH)
  have smooth (v : ℝ) (hv : v ∈ Icc b.start b.stop) :=
    smooth_on_slice (a := b.lo) (b := b.hi) (L := L) (v := v • Cartesian.e none)
      (f := f) (near v hv)
  have scale (v) (hv : v ∈ Icc b.start b.stop) (x : Cell b) (α : Word) :
      jet α (k.normalizedTrace ε) (event v x) = normalUnits ε (jet α f (event v x)) :=
    jet_linear (near v hv x).self_of_nhds (normalUnits ε) α
  have first (x : Cell b) (α : Word) (ha : α.length ≤ 13) :
      ‖normalUnits ε (jet α f (event b.start x))‖ ≤ B := by
    rw [← scale _ (left_mem_Icc.mpr b.time)]
    exact initial x α ha
  have start := clock.pos _ (left_mem_Icc.mpr clock.ordered)
  have mass (v : ℝ) (hv : v ∈ Icc b.start b.stop) :=
    Higher.physical_mass (q := k.q) (F := k.F) (ε := ε) b.lo b.hi L
      (v • Cartesian.e none) E (n+1)
      (show 0 ≤ p v from (Higher.base_pos _ start (clock.pos v hv)).le)
      (clock.pos v hv).le (fun x => (hJ v hv x).1) (fun x => (hJ v hv x).2) (prev v hv)
  have hit := win b.lo b.hi size.1 size.2.1 size.2.2.1 size.2.2.2 b.start b.stop _ μ n N f
    (energyUnits ε) (normalUnits ε) he.2.le le_rfl hn hN hcap clock
    (energyUnits_lower he.1 he.2.le) (normalUnits_upper he.1 he.2.le)
    smooth mass first s hs z β len
  rw [shrink_low_eq] at hit
  change w s ^ low β * ‖jet β (k.normalizedTrace ε) (event s z)‖ ≤ B+1
  rw [scale _ hs]
  exact hit

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.low_from_next

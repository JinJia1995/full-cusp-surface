import MHDFourCusp.TiltedRowData

/-!
# A common multiplier threshold before descending the order

The old tame composition hypothesis takes all jets up to the old
order as inputs. It cannot be applied directly at a shorter order.
Recompute the composition constants on the very same compact set,
then take a single finite bound before selecting the multiplier.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Set
open Recovery.Product
open PressureRows (Eigen)
open PressureEnergy (Fields)

def shorter (d : NativeData) (n : ℕ) (CF CO : ℝ) : NativeData :=
  {d with N := n, CF := CF, CO := CO}

theorem shorter_regular {d : NativeData} {n : ℕ} {CF CO : ℝ} (h : d.Regular) (hn : n ≤ d.N)
    (cost : RowComposition d.e (n-1) d.K d.U CF CO) :
    (d.shorter n CF CO).Regular := by
  refine ⟨h.amp,h.amp_le,h.units,h.lower,h.min,h.spacing,h.lapse,h.lapse_le,
    h.time,h.normal,h.side,h.clock,h.valid,h.inverse,h.smooth,h.state_smooth,
    h.clock_smooth,h.slope_smooth,?_,h.normalized,h.test,h.center,h.physical,h.metric,
    h.speed,h.tilt,h.drift,h.multiplier,h.low_one,?_,cost,h.mask,?_,h.spacing_nonneg,
    h.spacing_deriv,h.parameter_deriv,h.unit_value,h.unit_deriv,h.op_deriv⟩
  · intro α hα
    obtain ⟨ne,low⟩ := Finset.mem_erase.mp hα
    exact h.word_diff α (Finset.mem_erase.mpr ⟨ne,StripNorm.mem_lowWords.mpr
      ((StripNorm.mem_lowWords.mp low).trans_le hn)⟩)
  · intro β len small
    exact h.low_jets β (len.trans hn) (small.trans (Nat.add_le_add_right hn _))
  · intro ν β len
    exact h.branches ν β (len.trans (Nat.sub_le_sub_right hn 1))

def truncatedRowCharge (n : ℕ) (U M L P P₀ Γ K₂ B CF CO : ℝ) :=
  Fields.nativeRowCost (Hierarchy.lower n)
    ((1+2*P) * rowSourceCost (n-1) U CF CO P₀ Γ K₂ B * lowerWordCost M L)

theorem shorter_charge (d : NativeData) (n : ℕ) (CF CO : ℝ) :
    (d.shorter n CF CO).squaredCost =
      truncatedRowCharge n d.U d.M d.L d.P d.P₀ d.Γ d.K₂ d.B CF CO := rfl

theorem common_charge (N : ℕ) (e : Eigen) (K : Set Q) (U M L P P₀ Γ K₂ B : ℝ)
    (compact : IsCompact K) (reg : ∀ z ∈ K, (symbols e).RegularAt z) (hu : 0 ≤ U) :
    ∃ C ≥ (0:ℝ), ∀ n ≤ N, ∃ CF CO, RowComposition e (n-1) K U CF CO ∧
      truncatedRowCharge n U M L P P₀ Γ K₂ B CF CO ≤ C := by
  choose f g all using fun n : ℕ => row_composition e (n-1) compact reg hu
  let fee := fun n => truncatedRowCharge n U M L P P₀ Γ K₂ B (f n) (g n)
  let I := Finset.range (N+1)
  refine ⟨∑ n ∈ I, |fee n|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro n hn
  exact ⟨f n,g n,all n,(le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |fee k|) (fun _ _ => abs_nonneg _)
      (show n ∈ I from Finset.mem_range.mpr (Nat.lt_succ.mpr hn)))⟩

#print axioms shorter_regular
#print axioms common_charge
end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
end


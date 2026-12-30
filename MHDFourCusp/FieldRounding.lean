import MHDFourCusp.FieldData

/-!
# Rational interval certificates and finite sums
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {x y : ℝ} {l u : ℤ}

def Enclosure.test (c : Enclosure x) (l u : ℤ) : Bool :=
  c.valid && decide (l ≤ c.lo) && decide (c.hi ≤ u)

/-- Retain only proved outward rounded endpoints for the next calculation. -/
def Enclosure.round (c : Enclosure x) (l u : ℤ) (ok : c.test l u = true) :
    Enclosure x :=
  ⟨l,u,true,by
    intro _
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨(Int.cast_le.mpr ok.1.2).trans (c.sound ok.1.1).1,
      (c.sound ok.1.1).2.trans (Int.cast_le.mpr ok.2)⟩⟩

theorem Enclosure.bounds (c : Enclosure x) (ok : c.test l u = true) :
    (l : ℝ) / grid ≤ x ∧ x ≤ (u : ℝ) / grid := by
  obtain ⟨p,q⟩ := (c.round l u ok).sound rfl
  change (l : ℝ) ≤ grid*x at p
  change (grid : ℝ)*x ≤ u at q
  rw [div_le_iff₀ grid_pos,le_div_iff₀ grid_pos,mul_comm x]
  exact ⟨p,q⟩

def natBox (m : ℕ) : Enclosure (m : ℝ) := (enclosedInt m).change (by simp)

def Enclosure.power (c : Enclosure x) : (n : ℕ) → Enclosure (x^n)
  | 0 => oneBox.change (pow_zero _).symm
  | n+1 => ((c.power n).mul c).change (pow_succ _ _).symm

def rangeBox {f : ℕ → ℝ} (c : ∀ j, Enclosure (f j)) :
    (n : ℕ) → Enclosure (∑ j ∈ Finset.range n, f j)
  | 0 => (natBox 0).change (by simp)
  | n+1 => ((rangeBox c n).add (c n)).change (Finset.sum_range_succ ..).symm

def Enclosure.taylor (c : Enclosure x) (n : ℕ) :
    Enclosure (∑ j ∈ Finset.range n, x^j / (j.factorial:ℝ)) :=
  rangeBox (fun j => (c.power j).div (natBox j.factorial)) n

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Enclosure.bounds

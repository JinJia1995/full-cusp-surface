import MHDFourCusp.FieldIntegral

/-!
# Integer certificates for the two weighted sums
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Bump (ψ q)
open MeasureTheory

def nodeBox (n : ℕ) : Enclosure (node n) :=
  qBox.add (((oneBox.sub qBox).mul (natBox n)).div
    ((natBox 16).change (by norm_num : ((16:ℕ):ℝ) = 16)))

def valueBox (n : ℕ) : Enclosure (ψ (node n)) :=
  if h : n = 16 then (natBox 0).change (by rw [h,node_end,Bump.outside (by norm_num)]; simp)
  else (nodeBox n).bump

def ratioBox (i j k : Family) : Enclosure (rayRatio i j k) :=
  (gapBox i k).div (gapBox i j)

def sampleBox {l : ℝ} (c : Enclosure l) (n : ℕ) : Enclosure (sample l (node n)) :=
  qBox.add (c.mul ((nodeBox n).sub qBox))

def weightBox {l : ℝ} (c : Enclosure l) (s : ℕ) : Enclosure (weightedSum l s) :=
  rangeBox (fun n => ((valueBox n).sub (valueBox (n+1))).mul
    (sampleBox c (n+s)).slopeBox) 16

def sideBox (i j k : Family) (s : ℕ) : Enclosure (sumSide i j k s) :=
  (weightBox (ratioBox i j k) s).div
    ((qBox.slopeBox.mul qBox.bump).mul (gapBox i j))

variable {i j k : Family}

theorem ratio_ok (h : (ratioBox i j k).test (-grid) grid = true) :
    rayRatio i j k ∈ Icc (-1:ℝ) 1 := by
  have e := (ratioBox i j k).bounds h
  norm_num [grid] at e
  exact e

def crossBox (i j k : Family) (hd : 0 < Δ b₀ i j)
    (h : (ratioBox i j k).test (-grid) grid = true) : Enclosure (normCross i j k) :=
  let a := sideBox i j k 1
  let b := sideBox i j k 0
  ⟨a.lo,b.hi,a.valid && b.valid,by
    intro hp
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp hp
    obtain ⟨u,v⟩ := integral_bracket hd (ratio_ok h)
    exact ⟨(a.sound ha).1.trans (mul_le_mul_of_nonneg_left u grid_pos.le),
      (mul_le_mul_of_nonneg_left v grid_pos.le).trans (b.sound hb).2⟩⟩

theorem cross_interval {a b : ℤ} (hd : 0 < Δ b₀ i j)
    (h : (ratioBox i j k).test (-grid) grid = true)
    (ok : (crossBox i j k hd h).gives a b = true) :
    Milli (normCross i j k) a b := (crossBox i j k hd h).report ok

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.ratio_ok
#print axioms MHDFourCusp.MHD.General.SingleBump.cross_interval

import MHDFourCusp.TiltedLowerRowCore

/-!
# The actual native input and the normal curl

The compatibility row in the divergence is corrected by subtracting
the normal curl times the physical residual. Keep that correction
separate. The remaining input consists of the original five row
equations evaluated on the differentiated column. This split uses
no lower bound for the spacing.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp
open PressureEnergy (Graph Col)
open PressureRows (Axis)

def nativeRowInput (G : Graph) (W : Point → Col) (p : Point) : State :=
  let b := G.c p
  let e := lowerNativeRows b (Graph.diff W p)
  e.v + ∑ i, b.C i (e.compat i)

def nativeRow (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ) (g : ℝ) : ℝ :=
  lowerWork G W p a (g • (G.c p).M (nativeRowInput G W p))

def curlRow (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ) (g : ℝ) : ℝ :=
  lowerWork G W p a (g • lowerNonJCurl (G.c p) (Graph.diff W p))

theorem rowRemainder_eq (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ) (g : ℝ) :
    rowRemainder G W p a g = nativeRow G W p a g - curlRow G W p a g := by
  simp only [rowRemainder, nativeRow, nativeRowInput, curlRow, lowerNonJCurl,
    map_sub, Finset.sum_sub_distrib, ← add_sub_assoc, smul_sub]

theorem nativeRow_add_curl (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ) (g : ℝ) :
    rowRemainder G W p a g + curlRow G W p a g = nativeRow G W p a g :=
  sub_eq_iff_eq_add.mp (rowRemainder_eq G W p a g).symm |>.symm

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.rowRemainder_eq

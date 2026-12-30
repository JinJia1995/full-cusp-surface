import MHDFourCusp.TiltedJointDefect
import MHDFourCusp.TiltedJointRough
import MHDFourCusp.EntranceCurlRows

/-!
# The top identity on the common cut

The two terms with no factor of J are evaluated on the actual five
commuted rows. All other terms in the identity are the same functions
already used in the individual estimates. The sign of the curl is fixed
before either component is bounded.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open PressureRows (Axis)
open PressureEnergy (Graph totalDiv spaceDiv)
open Recovery.Product
open StripNorm (topWords)

variable (k : Cut)

def fineWork (α : Word) (x : Point) :=
  let p := k.F x
  let b := Top.c k.q p
  let e := k.err α x
  let H := Top.A k.q p
  k.g x * (2*H (k.Z α x) (b.M (e.v + ∑ i, b.C i (e.compat i))) +
    ∑ i, 2*H (k.Y α x i) (b.M (e.compat i) - e.k i • b.R))

def fineExcess (m v L₀ : ℝ) (x : Point) :=
  (∑ α ∈ topWords Index k.N, m ^ (2*power α) * k.fineWork α x) -
    k.topCharge m v L₀ x

variable {k} {x : Point} {m ε M L c P A B K C : ℝ}

theorem Core.equation_top (h : k.Core x m ε M L c P A B K C)
    (hg : k.Germs x) (α : Word) :
    totalDiv (k.highFlux α) x =
      k.fineWork α x + k.roughWork α x + k.localWork α x + k.defectWork α x +
        entranceCurlWork k.q k.t k.d₀ k.g α x := by
  let p := k.F x
  let d := h.transport
  have hh : (base k.q).Smooth (k.W α) p := hg.smooth.frame.smooth (h.column hg α)
  have hd := entrance_word_divergence_rows k.q k.t k.d₀ k.g x α d.tm d.nm d.tr
    d.diff hg.time d.normal hg.smooth hh
  dsimp only at hd
  rw [totalDiv,spaceDiv,← add_assoc]
  refine hd.trans ?_
  unfold fineWork roughWork localWork defectWork entranceCurlWork
  dsimp only [Z,Y,LZ,LB,readout,err,F,W,bracket,Coupling.roughZ,Coupling.roughB,Graph.Z,Top.c]
  have hJ : k.q.J (affineClock k.t k.d₀ k.g x) = ((base k.q).c (affineClock k.t k.d₀ k.g x)).J := rfl
  rw [hJ]
  simp only [map_add,map_sub,map_neg,neg_smul,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,mul_neg,Finset.sum_neg_distrib]
  ring

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.equation_top

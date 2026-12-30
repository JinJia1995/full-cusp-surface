import MHDFourCusp.FormationWords

/-!
# Magnetic compatibility is a closed linear constraint

The trace is evaluated on the same first derivatives that enter the
Sobolev norm. The identity in L² is equivalent to the original weak
constraint on the full spatial cover.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev

open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open scoped ContDiff InnerProductSpace

abbrev ScalarMode := Lp ℝ 2 (volume : Measure TorusCylinder)

def magneticPart (N : ℕ) (j : Fin 3) : Block N →L[ℝ] ScalarMode :=
  ((coord (mag j)).compLpL 2 volume).comp (read N [j])

def magnetic (N : ℕ) : Block N →L[ℝ] ScalarMode := ∑ j, magneticPart N j

variable {N : ℕ}

private theorem scalar_zero (f : ScalarMode) : (⇑f ∘ quotient =ᵐ[volume] 0) ↔ f = 0 := by
  constructor
  · intro h
    have hr : ⇑f ∘ quotient =ᵐ[volume.restrict cylinder] 0 := ae_restrict_of_ae h
    have eq : Lp.compMeasurePreserving quotient cover_measure f = 0 :=
      Lp.ext ((Lp.coeFn_compMeasurePreserving f cover_measure).trans
        (hr.trans (Lp.coeFn_zero ℝ 2 _).symm))
    apply norm_eq_zero.mp
    rw [← Lp.norm_compMeasurePreserving f cover_measure,eq,norm_zero]
  · rintro rfl
    exact cover_ae (P := fun x => (0 : ScalarMode) x = 0) (Lp.coeFn_zero ℝ 2 _)

theorem magnetic_ae (X : Block N) :
    ⇑(magnetic N X) ∘ quotient =ᵐ[volume]
      fun z => ∑ j, lift (words X [j]) z (mag j) := by
  let V := fun j => magneticPart N j X
  have each (j) : ⇑(V j) =ᵐ[volume] fun q => words X [j] q (mag j) :=
    (coord (mag j)).coeFn_compLpL (words X [j])
  have all : ⇑(magnetic N X) =ᵐ[volume] fun q => ∑ j, words X [j] q (mag j) := by
    rw [magnetic,Fin.sum_univ_three,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
    filter_upwards [Lp.coeFn_add (V 0 + V 1) (V 2),Lp.coeFn_add (V 0) (V 1),
      each 0,each 1,each 2] with q h₁ h₂ h₀ ha hb
    change (V 0 + V 1 + V 2) q = _
    rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₀,ha,hb,Fin.sum_univ_three]
  exact cover_ae (P := fun q => magnetic N X q = ∑ j, words X [j] q (mag j)) all

theorem magnetic_iff (X : Block N) : Solenoidal (words X) ↔ magnetic N X = 0 := by
  rw [← scalar_zero]
  exact ⟨fun h => (magnetic_ae X).trans h,fun h => (magnetic_ae X).symm.trans h⟩

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.magnetic_iff

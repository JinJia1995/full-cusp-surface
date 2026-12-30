import MHDFourCusp.FormationLift

/-!
# The finite Hilbert sum of physical L² derivatives

The zeroth word is the original datum. Higher words are ordered weak
spatial derivatives, including all repeated words. Values beyond N in
the unrestricted indexing of Jets are irrelevant and can be set to zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev

open Cusp Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

abbrev Block (N : ℕ) := PiLp 2 (fun _ : Orders N => Mode)

def collect (N : ℕ) (J : Jets) : Block N :=
  (WithLp.equiv 2 (Orders N → Mode)).symm fun i => J (List.ofFn i.2)

def read (N : ℕ) (α : List (Fin 3)) : Block N →L[ℝ] Mode :=
  if h : α.length ≤ N then PiLp.proj 2 (fun _ => Mode) ⟨⟨α.length,Nat.lt_succ_of_le h⟩,α.get⟩
  else 0

variable {N : ℕ} {J : Jets} {α : List (Fin 3)}

def words (X : Block N) : Jets := fun α => read N α X

theorem words_collect (J : Jets) (h : α.length ≤ N) : words (collect N J) α = J α := by
  rw [words,read,dif_pos h,PiLp.proj_apply]
  change J (List.ofFn α.get) = J α
  rw [List.ofFn_get]

theorem collect_norm (J : Jets) (N : ℕ) : ‖collect N J‖^2 = sizeSq N J :=
  PiLp.norm_sq_eq_of_L2 _ _

private theorem get_word {k : ℕ} (a : Fin k → Fin 3) : HEq (List.ofFn a).get a := by
  generalize eq : List.ofFn a = α
  have len : α.length = k := (congrArg List.length eq.symm).trans List.length_ofFn
  subst k
  exact heq_of_eq (List.ofFn_injective ((List.ofFn_get α).trans eq.symm))

theorem collect_words (X : Block N) : collect N (words X) = X := by
  ext i : 1
  rcases i with ⟨⟨k,hk⟩,a⟩
  change words X (List.ofFn a) = X ⟨⟨k,hk⟩,a⟩
  have h : (List.ofFn a).length ≤ N := by rw [List.length_ofFn]; omega
  rw [words,read,dif_pos h,PiLp.proj_apply]
  apply congrArg (fun i : Orders N => X i)
  exact Sigma.ext (Fin.ext List.length_ofFn) (get_word a)

theorem words_norm (X : Block N) : sizeSq N (words X) = ‖X‖^2 := by
  rw [← collect_norm,collect_words]

theorem Weak.collect (hJ : Weak N J) : Weak N (words (Sobolev.collect N J)) := by
  intro α hα j
  rw [words_collect J hα.le,words_collect J (show (α++[j]).length ≤ N by simp; omega)]
  exact hJ α hα j

theorem Solenoidal.collect (hJ : Solenoidal J) (h : 1 ≤ N) :
    Solenoidal (words (Sobolev.collect N J)) := by
  have single (i : Fin 3) : words (Sobolev.collect N J) [i] = J [i] :=
    words_collect J h
  simpa only [Solenoidal,single] using hJ

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.collect_words
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.words_norm

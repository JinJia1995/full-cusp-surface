import FriedrichsCylinderEnergyCutoff
import FriedrichsTruncationBound

namespace Cusp.LocalConstruction
open Set Strip Cusp.Chain
open scoped ContDiff
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

def energyCutoffDirection (n : ℕ) (j : Fin 3) (x : Cylinder3 p q) : ℝ :=
  directional ax j (fun y : Point 2 => dataBump (y 0/((n:ℝ)+1))) (cylinderSection x)

theorem energyCutoff_hasDerivAt (n : ℕ) (j : Fin 3) (z : Point 2) :
    HasDerivAt (fun r : ℝ => energyCutoff (p := p) (q := q) n (cover3 (z+r • ax j)))
      (energyCutoffDirection (p := p) (q := q) n j (cover3 z)) 0 := by
  let f := fun y : Point 2 => dataBump (y 0/((n:ℝ)+1))
  have hf : ContDiff ℝ ∞ f :=
    dataBump.contDiff.comp ((contDiff_apply ℝ ℝ 0).div_const _)
  have hi : HasDerivAt (fun r : ℝ => z+r • ax j) (ax j) 0 := by
    simpa only [one_smul,zero_add] using
      ((hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id' (0:ℝ)).smul_const (ax j)))
  have hf' : HasFDerivAt f (fderiv ℝ f z) (z+(0:ℝ) • ax j) := by
    simpa only [zero_smul,add_zero] using (hf.differentiable (by simp) z).hasFDerivAt
  have h := hf'.comp_hasDerivAt 0 hi
  change HasDerivAt (fun r : ℝ => f (z+r • ax j)) (directional ax j f (cylinderSection (cover3 (p := p) (q := q) z))) 0
  have hj := cylinderJet_cover3 ax [j] (energyCutoff (p := p) (q := q) n) z
  change directional ax j f (cylinderSection (cover3 (p := p) (q := q) z)) = directional ax j f z at hj
  rw [hj]
  exact h

theorem energyCutoffDirection_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n j (x : Cylinder3 p q), |energyCutoffDirection n j x| ≤ C := by
  obtain ⟨C,hC,h⟩ := cutoff_mixed_uniform 1
  refine ⟨C,hC,fun n j x => ?_⟩
  simpa only [Real.norm_eq_abs] using h ((n:ℝ)+1) (by exact le_add_of_nonneg_left (Nat.cast_nonneg n)) [j] (by simp) (cylinderSection x)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.energyCutoff_hasDerivAt
#print axioms Cusp.LocalConstruction.energyCutoffDirection_uniform

import FriedrichsExactCommuted
import FriedrichsJointQuotient

namespace Cusp.LocalConstruction
open Set Strip Cusp.Chain
open scoped ContDiff
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "d" => (fun j : Option (Fin 3) => Option.elim j ((1,0) : ℝ × Point 2)
  (fun i => (0,ax i)))

def jointJet (U : ℝ × Cylinder3 p q → E) (α : List (Fin 3)) (z : ℝ × Cylinder3 p q) : E :=
  cylinderJet ax α (fun x => U (z.1,x)) z.2

def jointJetTime (U : ℝ × Cylinder3 p q → E) (α : List (Fin 3)) (z : ℝ × Cylinder3 p q) : E :=
  directional d none (mixed d (α.map some) (fun z => U (z.1,cover3 z.2))) (z.1,cylinderSection z.2)

theorem jointJet_continuous (U : ℝ × Cylinder3 p q → E)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2))) (α : List (Fin 3)) :
    Continuous (jointJet U α) := by
  apply continuous_of_joint_cylinder_lift
  convert (Cusp.Embedding.mixed_smooth d (α.map some) hs).continuous using 1
  funext z
  exact (cylinderJet_cover3 ax α (fun x => U (z.1,x)) z.2).trans
    (congrFun (lifted_mixed_slice _ hs z.1 α) z.2).symm

theorem jointJetTime_cover (U : ℝ × Cylinder3 p q → E)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2))) (α : List (Fin 3))
    (t : ℝ) (y : Point 2) :
    jointJetTime U α (t,cover3 y) =
      directional d none (mixed d (α.map some) (fun z : ℝ × Point 2 => U (z.1,cover3 z.2))) (t,y) := by
  let g := fun z : ℝ × Point 2 => U (z.1,cover3 z.2)
  let z := cylinderSection (cover3 (p := p) (q := q) y)
  have ha := lifted_mixed_time g hs t z α
  have hb := lifted_mixed_time g hs t y α
  have he : (fun r => mixed ax α (fun x => g (r,x)) z) =
      (fun r => mixed ax α (fun x => g (r,x)) y) := by
    funext r
    change mixed ax α ((fun x => U (r,x)) ∘ cover3) z = mixed ax α ((fun x => U (r,x)) ∘ cover3) y
    rw [← cylinderJet_cover3 ax α (fun x => U (r,x)) z,
      ← cylinderJet_cover3 ax α (fun x => U (r,x)) y, cover3_cylinderSection]
  rw [he] at ha
  exact ha.unique hb

theorem jointJetTime_continuous (U : ℝ × Cylinder3 p q → E)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2))) (α : List (Fin 3)) :
    Continuous (jointJetTime U α) := by
  apply continuous_of_joint_cylinder_lift
  convert (Cusp.Embedding.mixed_smooth d [none] (Cusp.Embedding.mixed_smooth d (α.map some) hs)).continuous using 1
  funext z
  exact jointJetTime_cover U hs α z.1 z.2

theorem jointJet_hasDerivAt (U : ℝ × Cylinder3 p q → E)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2))) (α : List (Fin 3))
    (t : ℝ) (x : Cylinder3 p q) :
    HasDerivAt (fun r => jointJet U α (r,x)) (jointJetTime U α (t,x)) t := by
  obtain ⟨y,rfl⟩ := cover3_surjective x
  simp only [jointJet, cylinderJet_cover3,jointJetTime_cover U hs α t y]
  exact lifted_mixed_time _ hs t y α

theorem jointJet_hasSpatialDerivAt (U : ℝ × Cylinder3 p q → E)
    (hs : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2))) (α : List (Fin 3))
    (j : Fin 3) (t : ℝ) (y : Point 2) :
    HasDerivAt (fun r : ℝ => jointJet U α (t,cover3 (y+r • ax j)))
      (jointJet U (j::α) (t,cover3 y)) 0 := by
  let f := fun z : Point 2 => U (t,cover3 z)
  have hf : ContDiff ℝ ∞ f := hs.comp (contDiff_const.prodMk contDiff_id)
  have hi : HasDerivAt (fun r : ℝ => y+r • ax j) (ax j) 0 := by
    simpa only [one_smul,zero_add] using
      ((hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id' (0:ℝ)).smul_const (ax j)))
  have hF : HasFDerivAt (mixed ax α f) (fderiv ℝ (mixed ax α f) y) (y+(0:ℝ) • ax j) := by
    simpa only [zero_smul,add_zero] using
      ((Cusp.Embedding.mixed_smooth ax α hf).differentiable (by simp) y).hasFDerivAt
  simp only [jointJet,cylinderJet_cover3,mixed_cons]
  change HasDerivAt (fun r : ℝ => mixed ax α f (y+r • ax j)) (mixed ax α (directional ax j f) y) 0
  rw [← Cusp.Reg.commute_dir ax α j hf]
  exact hF.comp_hasDerivAt 0 hi

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.jointJet_hasDerivAt
#print axioms Cusp.LocalConstruction.jointJet_hasSpatialDerivAt
#print axioms Cusp.LocalConstruction.jointJetTime_continuous

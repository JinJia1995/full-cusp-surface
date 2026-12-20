import FullCuspRank
import FullCuspScaled
import FullCuspGraphGlue

/-! Derivatives of the graph in a direction of fixed label.

At each transverse position one cut is used for the whole vertical
line. A first derivative on that cut varies at most linearly in time
and in the amplitude label. Both constants come from its second jet.
-/
namespace Cusp.FullGraph
open Set Filter Cartesian Chain FullAtlas FullAtlas.Cuts FullMixed
open scoped Topology ContDiff
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Cuts ι 2 E} {G : Geometry k} {B C D r : ℝ}
  {P : ι → Coord → Triple E}

def posPart (P : Coord → Triple E) : Coord → ℝ := fun z => (P z).1
def statePart (P : Coord → Triple E) : Coord → E := fun z => (P z).2.1

theorem first_parts {q : Coord → Triple E} {x : Coord} (h : ContDiffAt ℝ 12 q x) (d : Coord) :
    fderiv ℝ (posPart q) x d = (fderiv ℝ q x d).1 ∧
    fderiv ℝ (statePart q) x d = (fderiv ℝ q x d).2.1 := by
  have diff := (h.differentiableAt (by norm_num)).hasFDerivAt
  exact ⟨DFunLike.congr_fun diff.fst.fderiv d,DFunLike.congr_fun diff.snd.fst.fderiv d⟩

theorem fixed_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Coord →L[ℝ] F)
    (bound : ∀ j, ‖L (dir j)‖ ≤ B) (d : Space 2) (hd : ‖d‖ ≤ 1) :
    ‖L (Chart.fixedLabel d)‖ ≤ 3*B := by
  have eq : Chart.fixedLabel d = d none • dir none +
      d (some (0 : Fin 2).succ) • dir (some (0 : Fin 2).succ) +
      d (some (1 : Fin 2).succ) • dir (some (1 : Fin 2).succ) := by
    change Chart.fixedLabel d = d none • ((1,0) : Coord) + d (some (0 : Fin 2).succ) • Chart.tangent 0 +
      d (some (1 : Fin 2).succ) • Chart.tangent 1
    ext i
    · simp [Chart.fixedLabel,Chart.tangent]
    · fin_cases i <;> simp [Chart.fixedLabel,Chart.tangent,transverse,Pi.single_apply]
    · simp [Chart.fixedLabel,Chart.tangent]
  have one (j : Cartesian.Index 2) : ‖d j • L (dir j)‖ ≤ B := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm d j).trans hd)).trans (bound j)
  rw [eq,map_add,map_add,map_smul,map_smul,map_smul]
  exact (norm_add_le _ _).trans (by
    apply (add_le_add ((norm_add_le _ _).trans (add_le_add (one _) (one _))) (one _)).trans
    linarith)

namespace Pieces
variable (p : Pieces k P B)
include p

theorem label_lip (j : Cartesian.Index 2) (i : ι) (y : Y 2) {t a b : ℝ}
    (ht : t ∈ Icc k.b (k.H i y)) (ha : a ∈ Ioo (-k.R) k.R) (hb : b ∈ Ioo (-k.R) k.R) :
    dist (mixed dir [j] (P i) (t,y,a)) (mixed dir [j] (P i) (t,y,b)) ≤ B * dist a b := by
  have rate (z) (hz : z ∈ Ioo (-k.R) k.R) :
      HasDerivAt (fun r => mixed dir [j] (P i) (t,y,r))
        (mixed dir [j,some 0] (P i) (t,y,z)) z := by
    have reg := jet_one (α := [j]) (n := 12) (p.regular i y t ht z hz) (by simp)
    have line : HasDerivAt (fun u => (t,y,u)) (dir (some 0)) z :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    exact (reg.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt _ line
  have bound (z) (hz : z ∈ Ioo (-k.R) k.R) :
      ‖deriv (fun r => mixed dir [j] (P i) (t,y,r)) z‖ ≤ B := by
    rw [(rate z hz).deriv]
    exact p.bound i y t ht z hz _ (by simp)
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_Ioo (-k.R) k.R).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (rate z hz).differentiableAt) bound hb ha

theorem first_bound (i : ι) (y : Y 2) {t a : ℝ}
    (ht : t ∈ Icc k.b (k.H i y)) (ha : a ∈ Ioo (-k.R) k.R)
    (d : Space 2) (hd : ‖d‖ ≤ 1) :
    |fderiv ℝ (posPart (P i)) (t,y,a) (Chart.fixedLabel d)| ≤ 3*B ∧
    ‖fderiv ℝ (statePart (P i)) (t,y,a) (Chart.fixedLabel d)‖ ≤ 3*B := by
  have test := fixed_bound (fderiv ℝ (P i) (t,y,a))
    (fun j => p.bound i y t ht a ha [j] (by simp)) d hd
  obtain ⟨hp,hq⟩ := first_parts (p.regular i y t ht a ha) (Chart.fixedLabel d)
  rw [hp,hq,← Real.norm_eq_abs]
  exact ⟨(norm_fst_le _).trans test,(norm_fst_le _).trans ((norm_snd_le _).trans test)⟩

theorem first_lip (i : ι) (y : Y 2) {t s a b : ℝ}
    (ht : t ∈ Icc k.b (k.H i y)) (hs : s ∈ Icc k.b (k.H i y))
    (ha : a ∈ Ioo (-k.R) k.R) (hb : b ∈ Ioo (-k.R) k.R)
    (d : Space 2) (hd : ‖d‖ ≤ 1) :
    |fderiv ℝ (posPart (P i)) (t,y,a) (Chart.fixedLabel d) -
      fderiv ℝ (posPart (P i)) (s,y,b) (Chart.fixedLabel d)| ≤ 3*B*(dist a b + dist t s) := by
  let L := fderiv ℝ (P i) (t,y,a) - fderiv ℝ (P i) (s,y,b)
  have bound (j : Cartesian.Index 2) : ‖L (dir j)‖ ≤ B*(dist a b + dist t s) := by
    change ‖mixed dir [j] (P i) (t,y,a) - mixed dir [j] (P i) (s,y,b)‖ ≤ _
    rw [← dist_eq_norm,mul_add]
    exact (dist_triangle _ _ _).trans (add_le_add (p.label_lip j i y ht ha hb)
      (p.time_lip (α := [j]) (by simp) i y ht hs hb))
  have test := fixed_bound L bound d hd
  rw [(first_parts (p.regular i y t ht a ha) _).1,
    (first_parts (p.regular i y s hs b hb) _).1,← Real.norm_eq_abs,mul_assoc (3:ℝ)]
  exact (norm_fst_le (L (Chart.fixedLabel d))).trans test

end Pieces
end
end Cusp.FullGraph
#print axioms Cusp.FullGraph.Pieces.first_lip

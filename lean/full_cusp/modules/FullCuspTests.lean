import FullCuspSine
import FullCuspReduction
import FullCuspPeriodic

/-!
# Transferring the physical derivative bounds to the clocks

On each cut only a uniform bound on the first three derivatives of
the spacing is needed. Smallness of derivatives containing an angular
letter is required for the flat cut alone. The position and spacing
identities on overlap regions give the same smallness for all other
cuts after one time integration.
-/
namespace Cusp.FullSine
noncomputable section
open Set Filter FullCover FullLeaves FullLeaves.Well FullSchur
open Chain FullAtlas FullAtlas.Cuts FullAtlas.Cuts.PlaneControl
open scoped Topology ContDiff
open FullMixed (dir)

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} {G : Geometry g} {h : PlaneControl G}
  {f : ι → X → ℝ} {C K : ℝ}

abbrev Letter := Cartesian.Index 2

structure Tests (h : PlaneControl G) (f : ι → X → ℝ) (K C : ℝ) : Prop where
  nonneg : 0 ≤ K
  eq : ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ x ∈ Icc (-g.R) g.R,
    f i (t,y,x) = g.P i 1 t y x
  room : ∀ i y, ∀ x ∈ Icc (-G.r) G.r, 2*G.k ≤ g.P i 3 (g.H i y) y x
  control : ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ x ∈ Ioo (-g.R) g.R,
    ContDiffAt ℝ 3 (f i) (t,y,x) ∧
      ∀ α : List Letter, α.length ≤ 3 → |mixed dir α (f i) (t,y,x)| ≤ K
  flat : ∀ y, ∀ t ∈ Icc g.b h.Tf, ∀ x ∈ Ioo (-g.R) g.R,
    ∀ α : List Letter, α.length ≤ 2 → (∃ j : Fin 2, some j.succ ∈ α) →
      |mixed dir α (f h.base) (t,y,x)| ≤ C*h.ε

theorem le23 : (2 : WithTop ℕ∞) ≤ 3 :=
  Nat.cast_le.mpr (by decide : 2 ≤ (3:ℕ))

theorem short_smooth {p : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ 3 p x) {w : List Letter} (hw : w.length ≤ 2) :
    ContDiffAt ℝ 1 (mixed dir w p) x := by
  match w with
  | [] => exact hf.of_le (by norm_num)
  | [i] => exact (hf.fderiv_right (m := 1) le23).clm_apply contDiffAt_const
  | [i,j] =>
    have h₁ : ContDiffAt ℝ 2 (directional dir i p) x :=
      (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    exact (h₁.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  | _::_::_::_ => simp at hw

theorem hess_word {p : X → ℝ} {x : X} (hf : ContDiffAt ℝ 3 p x) (i j : Letter) :
    hess p x (dir i) (dir j) = mixed dir [j,i] p x := by
  have fd := (hf.fderiv_right (m := 1) le23).differentiableAt le_rfl
  have cmp := (ContinuousLinearMap.apply ℝ ℝ (dir j)).hasFDerivAt.comp x fd.hasFDerivAt
  exact (congrArg (fun L : X →L[ℝ] ℝ => L (dir i)) cmp.fderiv).symm

@[simp] theorem dir_t : dir none = et := rfl
@[simp] theorem dir_a : dir (some 0) = ea := rfl
@[simp] theorem dir_y (i : Fin 2) : dir (some i.succ) = ey i := by
  simp [dir,ey]

namespace Tests
variable (d : Tests h f K C)
include d

theorem word_bounds {w : List Letter} (hw : w.length ≤ 2)
    (ang : ∃ j : Fin 2, some j.succ ∈ w) :
    WordBounds h f dir w C K := by
  refine ⟨d.nonneg,?_,?_,?_⟩
  · intro i y x hx t ht
    have reg := short_smooth (d.control i y t ht x hx).1 hw
    have line : Continuous (fun u : ℝ => (u,y,x)) :=
      continuous_id.prodMk continuous_const
    exact (reg.continuousAt.comp (f := fun u => (u,y,x)) (x := t)
      line.continuousAt).continuousWithinAt
  · intro y x hx t ht
    rw [Real.norm_eq_abs]
    exact d.flat y t ht x hx w hw ang
  · intro i y x hx t ht
    obtain ⟨smooth,ub⟩ := d.control i y t (Ioo_subset_Icc_self ht) x hx
    have hi := ub (w ++ [none]) (by simp; omega)
    rw [Embedding.mixed_append] at hi
    refine ⟨(short_smooth smooth hw).differentiableAt le_rfl,?_⟩
    rw [Real.norm_eq_abs]
    exact hi

theorem small_word {w : List Letter} (hw : w.length ≤ 2)
    (ang : ∃ j : Fin 2, some j.succ ∈ w)
    (i : ι) (y : Angles) {t x : ℝ} (ht : t ∈ Icc g.b (g.H i y))
    (hx : x ∈ Ioo (-g.R) g.R) :
    |mixed dir w (f i) (t,y,x)| ≤ (C+K*h.width)*h.ε := by
  rw [← Real.norm_eq_abs]
  refine (d.word_bounds hw ang).transfer ?_ i y hx ht
  intro j z u hj hb a ha
  rw [d.eq _ _ _ hj a ha,d.eq _ _ _ hb a ha]
  exact g.P_eq _ _ _ _ (by decide) _ hj hb _ ha

theorem compression (i : ι) (y : Angles) {x : ℝ} (hx : x ∈ Icc (-G.r) G.r) :
    fderiv ℝ (f i) (g.H i y,y,x) et ≤ -G.a := by
  have top : g.H i y ∈ Icc g.b (g.H i y) := ⟨(g.high' i y).le,le_rfl⟩
  have ht := (d.control i y _ top x (G.restrict hx)).1
  have line : HasDerivAt (fun t => (t,y,x)) et (g.H i y) :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have der := (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ line
  have lim := (hasDerivAt_iff_tendsto_slope.mp der).mono_left (nhdsLT_le_nhdsNE _)
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT (g.high' i y)] with t live
  have hxx := Ioo_subset_Icc_self (G.restrict hx)
  rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr live.2)]
  change f i (t,y,x) - f i (g.H i y,y,x) ≥ _
  rw [d.eq _ _ _ (Ioo_subset_Icc_self live) _ hxx,d.eq _ _ _ top _ hxx]
  have inc : G.a*(g.H i y - t) ≤ g.P i 1 t y x - g.P i 1 (g.H i y) y x :=
    ((G.strip i).increment (Ioo_subset_Icc_self live)
      ((G.strip i).top_mem y) live.2.le hx).1
  linarith only [inc]

theorem physical (i : ι) (y : Angles) {x : ℝ} (hx : x ∈ Icc (-G.r) G.r) :
    Physical (f i) (g.H i y,y,x) K ((C+K*h.width)*h.ε) G.a := by
  have top : g.H i y ∈ Icc g.b (g.H i y) := ⟨(g.high' i y).le,le_rfl⟩
  obtain ⟨sm,bound⟩ := d.control i y _ top x (G.restrict hx)
  have hh := hess_word sm
  have tiny (w : List Letter) (hw : w.length ≤ 2)
      (ang : ∃ j : Fin 2, some j.succ ∈ w) :=
    d.small_word hw ang i y top (G.restrict hx)
  refine ⟨sm.of_le le23,d.compression i y hx,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    rw [← dir_y]
    exact tiny [some j.succ] (by simp) ⟨j,by simp⟩
  · rw [← dir_t,hh]
    exact bound _ (by decide)
  · rw [← dir_t,← dir_a,hh]
    exact bound _ (by decide)
  · rw [← dir_t,← dir_a,hh]
    exact bound _ (by decide)
  · intro j
    rw [← dir_t,← dir_y,hh]
    exact tiny _ (by simp) ⟨j,by simp⟩
  · intro j
    rw [← dir_t,← dir_y,hh]
    exact tiny _ (by simp) ⟨j,by simp⟩
  · intro j
    rw [← dir_a,← dir_y,hh]
    exact tiny _ (by simp) ⟨j,by simp⟩
  · intro j
    rw [← dir_a,← dir_y,hh]
    exact tiny _ (by simp) ⟨j,by simp⟩
  · intro j l
    rw [← dir_y,← dir_y,hh]
    exact tiny _ (by simp) ⟨j,by simp⟩

end Tests
end
end Cusp.FullSine
#print axioms Cusp.FullSine.Tests.physical

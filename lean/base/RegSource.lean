import RegComm
import RegEquation

/-!
# The differentiated equation on the regular region

For comparison, retain the principal operator of the first solution.
The commutators are compared *before* they are estimated. The only
derivative of order N+2 outside the principal term falls on the smooth
reference field. The constants are chosen simultaneously over all triples
of fields and points satisfying the fixed bounds.
-/
namespace Cusp.Reg
open Entry Chain Filter Set LocalEnergy MeasureTheory Strip
open scoped ContDiff Topology
noncomputable section

variable {D J : Type*} {κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
  {e : κ → D} {t : κ} {σ : J → κ} {C : J → E → E →L[ℝ] E}
  {B : E → Form E} {F : J → E → Form E} {K N : ℕ}

/-- Data fixed before choosing a particular pair of smooth solutions. -/
structure System (e : κ → D) (t : κ) (σ : J → κ) (C : J → E → E →L[ℝ] E)
    (B : E → Form E) (F : J → E → Form E) (K N : ℕ) where
  W : Set E
  compact : IsCompact W
  order : N ≤ 2*K+1
  spatial : ∀ j, σ j ≠ t
  L : ℝ
  nonneg : 0 ≤ L
  lower : ℝ
  upper : ℝ
  pos : 0 < lower
  up : 0 ≤ upper
  hC : ∀ j, ∀ w ∈ W, ContDiffAt ℝ ∞ (C j) w
  hB : ∀ w ∈ W, ContDiffAt ℝ 1 B w
  hF : ∀ j, ∀ w ∈ W, ContDiffAt ℝ 1 (F j) w
  sym : ∀ w ∈ W, ∀ p q, B w p q = B w q p
  symF : ∀ j, ∀ w ∈ W, ∀ p q, F j w p q = F j w q p
  fact : ∀ j, ∀ w ∈ W, ∀ p q, F j w p q = B w p (C j w q)
  metric : ∀ w ∈ W, ∀ p, lower * ‖p‖^2 ≤ B w p p ∧ B w p p ≤ upper * ‖p‖^2

namespace System
variable (s : System e t σ C B F K N)

structure At (u v : D → E) (x : D) : Prop where
  hu : ContDiff ℝ ∞ u
  hv : ContDiff ℝ ∞ v
  here : u x ∈ s.W
  there : v x ∈ s.W
  left : Solves e t σ C u x
  right : Solves e t σ C v x
  low : ∀ α : List κ, α.length ≤ K+1 → t ∉ α → ‖mixed e α u x‖ ≤ s.L
  ref : ∀ α : List κ, α.length ≤ N+2 → t ∉ α → ‖mixed e α v x‖ ≤ s.L

structure Sample where
  u : D → E
  v : D → E
  x : D
  valid : s.At u v x

end System

def defect (e : κ → D) (j : κ) (A : E → E →L[ℝ] E)
    (u v : D → E) (α : List κ) (x : D) :=
  remTerm e α (A ∘ u) (directional e j u) x -
  remTerm e α (A ∘ v) (directional e j v) x +
  (A (u x) - A (v x)) (mixed e α (directional e j v) x)

variable {u v : D → E} {x : D}

omit [Fintype J] in
theorem defect_split (e : κ → D) (j : κ) (A : E → E →L[ℝ] E)
    (α : List κ) (x : D) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    mixed e α (fun z => A (u z) (directional e j u z)) x -
    mixed e α (fun z => A (v z) (directional e j v z)) x =
    A (u x) (directional e j (mixed e α (u-v)) x) + defect e j A u v α x := by
  have hsub : directional e j (u-v) = directional e j u - directional e j v :=
    mixed_sub e [j] hu hv
  have hdu : ContDiff ℝ ∞ (directional e j u) := Composition.smooth e [j] hu
  have hdv : ContDiff ℝ ∞ (directional e j v) := Composition.smooth e [j] hv
  rw [commute_dir (u := u-v) e α j (hu.sub hv),hsub,mixed_sub e α hdu hdv,Pi.sub_apply,map_sub]
  simp only [defect,remTerm,Function.comp_apply,ContinuousLinearMap.sub_apply]
  abel

namespace System
variable {s : System e t σ C B F K N}

theorem At.equation (p : s.At u v x) (α : List κ) :
    directional e t (mixed e α (u-v)) x +
      ∑ j, C j (u x) (directional e (σ j) (mixed e α (u-v)) x) =
    -(∑ j, defect e (σ j) (C j) u v α x) := by
  have hu := commuted α p.hu (fun j => s.hC j _ p.here) p.left
  have hv := commuted α p.hv (fun j => s.hC j _ p.there) p.right
  have he := congrArg₂ (· - ·) hu hv
  dsimp only at he
  rw [sub_zero,add_sub_add_comm,← Finset.sum_sub_distrib] at he
  simp_rw [fun j => defect_split e (σ j) (C j) α x p.hu p.hv] at he
  rw [Finset.sum_add_distrib,← add_assoc] at he
  have hd : directional e t (mixed e α (u-v)) =
      directional e t (mixed e α u) - directional e t (mixed e α v) := by
    rw [mixed_sub e α p.hu p.hv]
    exact mixed_sub e [t] (Composition.smooth e α p.hu) (Composition.smooth e α p.hv)
  rw [hd,Pi.sub_apply]
  exact eq_neg_of_add_eq_zero_left he

variable [DecidableEq κ] [Fintype κ] (s : System e t σ C B F K N)

def radius (p : s.Sample) : ℝ := Real.sqrt (spatialDensity e t N p.u p.v p.x)

theorem word_bound (p : s.Sample) {α : List κ} (ha : α ∈ Cell.spatialWords t (N+1)) :
    ‖mixed e α p.u p.x - mixed e α p.v p.x‖ ≤ s.radius p :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun β =>
    ‖mixed e β p.u p.x - mixed e β p.v p.x‖^2) (fun _ _ => sq_nonneg _) ha)

theorem spatial_jet :
    Jet e t (fun p : s.Sample => p.x) (fun p => p.x) s.radius (K+1) 0 (N+1) 0
      (fun p => p.u) (fun p => p.v) := by
  refine ⟨fun p => p.valid.hu.contDiffAt,fun p => p.valid.hv.contDiffAt,?_⟩
  intro α ha count
  have ht : t ∉ α := fun h => (not_le.mpr (List.count_pos_iff.mpr h)) count
  refine ⟨max 1 s.L,zero_le_one.trans (le_max_left _ _),?_⟩
  intro p
  refine ⟨(p.valid.ref α (by omega) ht).trans (le_max_right _ _),
    fun h => (p.valid.low α (by omega) ht).trans (le_max_right _ _),?_⟩
  exact (s.word_bound p (Cell.mem_spatialWords.mpr ⟨ha,ht⟩)).trans
    ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)))

set_option maxHeartbeats 1000000 in
theorem defect_bound (j : J) (α : List κ) (ha : α ∈ Cell.spatialWords t (N+1)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p : s.Sample,
      ‖defect e (σ j) (C j) p.u p.v α p.x‖ ≤ R * s.radius p := by
  obtain ⟨hα,ht⟩ := Cell.mem_spatialWords.mp ha
  have hj : fee t (σ j) ≤ 0 := by simp [fee,s.spatial j]
  have coef := s.spatial_jet.comp (by have := s.order; omega) s.compact
    (fun p => p.valid.here) (fun p => p.valid.there) (s.hC j)
  have g := s.spatial_jet.dir (σ j) hj
  rw [Nat.zero_sub] at g
  obtain ⟨P,hP,h⟩ := rem_control coef g s.order hα ht
  obtain ⟨Q,hQ,h'⟩ := coef.value
  refine ⟨P+Q*s.L,add_nonneg hP (mul_nonneg hQ s.nonneg),?_⟩
  intro p
  have hδ : |s.radius p| = s.radius p := abs_of_nonneg (Real.sqrt_nonneg _)
  have hd := (h p).2.2
  have hf := (h' p).2.2
  rw [hδ] at hd hf
  have hg : ‖mixed e α (directional e (σ j) p.v) p.x‖ ≤ s.L :=
    p.valid.ref (σ j::α) (by simp [hα]) (by simp [ht, Ne.symm (s.spatial j)])
  unfold defect
  rw [add_mul,mul_right_comm Q]
  exact (norm_add_le _ _).trans (add_le_add hd (((C j (p.u p.x) - C j (p.v p.x)).le_opNorm _).trans
    (mul_le_mul hf hg (norm_nonneg _) (mul_nonneg hQ (Real.sqrt_nonneg _)))))

theorem source_bound :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p : s.Sample, ∀ α ∈ Cell.spatialWords t (N+1),
    ‖directional e t (mixed e α (p.u-p.v)) p.x +
      ∑ j, C j (p.u p.x) (directional e (σ j) (mixed e α (p.u-p.v)) p.x)‖ ≤ R * s.radius p := by
  let W := ↥(Cell.spatialWords t (N+1))
  have part (α : W) (j : J) := s.defect_bound j α.val α.property
  choose R hn hb using part
  let T := fun α => ∑ j, R α j
  have hT (α) : 0 ≤ T α := Finset.sum_nonneg fun j _ => hn α j
  refine ⟨∑ α, T α,Finset.sum_nonneg fun α _ => hT α,?_⟩
  intro p α ha
  let w : W := ⟨α,ha⟩
  have le : T w ≤ ∑ β, T β := Finset.single_le_sum (f := T) (fun β _ => hT β)
    (Finset.mem_univ _)
  rw [p.valid.equation, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))
  unfold T
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => hb w j p

end System

end
end Cusp.Reg

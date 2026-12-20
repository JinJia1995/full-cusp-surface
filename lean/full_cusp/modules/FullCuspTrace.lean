import FullCuspEnvelope

/-!
# Derivatives along the contact surface

For each word of physical derivatives, first take the ambient
derivative and only then restrict it to the moving boundary.
Equality on the open overlap gives equality of the words up to
the lower of the two clocks by continuity. The remaining vertical
segment has length little-o of the change in transverse position.
-/
namespace Cusp.FullSine
noncomputable section
open Set Filter Asymptotics FullCover FullLeaves FullAtlas FullAtlas.Cuts Chain
open scoped Topology ContDiff
open FullMixed (dir)

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} {G : Geometry g} {h : PlaneControl G}
  {f p : ι → X → ℝ} {B C K : ℝ} {M : ℕ}

def Jet (g : Cuts ι 2 E) (p : ι → X → ℝ) (M : ℕ) (B : ℝ) : Prop :=
  ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ x ∈ Ioo (-g.R) g.R,
    ContDiffAt ℝ M (p i) (t,y,x) ∧ ∀ α : List Letter, α.length ≤ M →
      |mixed dir α (p i) (t,y,x)| ≤ B

def Common (g : Cuts ι 2 E) (p : ι → X → ℝ) : Prop :=
  ∀ i j y t, t ∈ Ioo g.b (g.H i y) → t ∈ Ioo g.b (g.H j y) →
    ∀ x ∈ Ioo (-g.R) g.R, p i (t,y,x) = p j (t,y,x)

def endpoint (v : g.Covered) (y : Angles) : X := (T v y,y,(chart v).center y)

def tr (v : g.Covered) (p : ι → X → ℝ) (α : List Letter) (y : Angles) :=
  mixed dir α (p (pick v y)) (endpoint v y)

theorem common_pos (g : Cuts ι 2 E) {k : ℕ} (hk : k ≤ 4)
    (eq : ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ x ∈ Ioo (-g.R) g.R,
      p i (t,y,x) = g.P i k t y x) : Common g p := by
  intro i j y t hi hj x hx
  rw [eq _ _ _ (Ioo_subset_Icc_self hi) _ hx,eq _ _ _ (Ioo_subset_Icc_self hj) _ hx]
  exact g.P_eq _ _ _ _ hk _ (Ioo_subset_Icc_self hi) (Ioo_subset_Icc_self hj) _
    (Ioo_subset_Icc_self hx)

theorem mixed_regular {F : X → ℝ} {z : X} (α : List Letter)
    (h : ContDiffAt ℝ M F z) (hw : α.length < M) :
    ContDiffAt ℝ 1 (mixed dir α F) z := by
  induction α generalizing M F with
  | nil =>
    exact h.of_le (by simpa using
      (Nat.cast_le (α := WithTop ℕ∞)).mpr (show 1 ≤ M by simpa using hw))
  | cons i w ih =>
    cases M with
    | zero => omega
    | succ m =>
      rw [mixed_cons]
      exact ih ((h.fderiv_right (m := m) (by simp)).clm_apply contDiffAt_const)
        (by simp at hw;exact hw)

open Tests

namespace Jet

variable (jets : Jet g p M B) (comm : Common g p) {α : List Letter}

include jets

theorem time_lip (hw : α.length < M) (i : ι) (y : Angles) {a : ℝ}
    (ha : a ∈ Ioo (-g.R) g.R) {u t : ℝ}
    (hu : u ∈ Icc g.b (g.H i y)) (ht : t ∈ Icc g.b (g.H i y)) :
    |mixed dir α (p i) (u,y,a) - mixed dir α (p i) (t,y,a)| ≤ B*|u-t| := by
  have rate (s : ℝ) (hs : s ∈ Icc g.b (g.H i y)) :
      HasDerivAt (fun r => mixed dir α (p i) (r,y,a)) (mixed dir (α++[none]) (p i) (s,y,a)) s := by
    rw [Embedding.mixed_append]
    have reg := mixed_regular α (jets i y s hs a ha).1 hw
    have line : HasDerivAt (fun r => (r,y,a)) (dir none) s :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact (reg.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt _ line
  have bounded (s : ℝ) (hs : s ∈ Icc g.b (g.H i y)) :
      ‖deriv (fun r => mixed dir α (p i) (r,y,a)) s‖ ≤ B := by
    rw [(rate s hs).deriv,Real.norm_eq_abs]
    exact (jets i y s hs a ha).2 _ (by simp;omega)
  simpa only [Real.norm_eq_abs] using (convex_Icc g.b (g.H i y)).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (rate s hs).differentiableAt) bounded ht hu

include comm

theorem overlap (hw : α.length < M) (i j : ι) (y : Angles)
    (order : g.H i y ≤ g.H j y) {a : ℝ} (ha : a ∈ Ioo (-g.R) g.R) :
    mixed dir α (p i) (g.H i y,y,a) = mixed dir α (p j) (g.H i y,y,a) := by
  let t := g.H i y
  have ht : g.b < t := g.high' i y
  have c (k : ι) (hk : t ≤ g.H k y) :
      Tendsto (fun s => mixed dir α (p k) (s,y,a)) (𝓝[<] t)
        (𝓝 (mixed dir α (p k) (t,y,a))) := by
    have sm := mixed_regular α (jets k y t ⟨ht.le,hk⟩ a ha).1 hw
    have line : Continuous (fun s : ℝ => (s,y,a)) := continuous_id.prodMk continuous_const
    exact (sm.continuousAt.comp (f := fun s => (s,y,a)) (x := t)
      line.continuousAt).continuousWithinAt
  apply tendsto_nhds_unique_of_eventuallyEq (c i le_rfl) (c j order)
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  have germ : p i =ᶠ[𝓝 (s,y,a)] p j := by
    have now : Continuous (fun q : X => q.1) := continuous_fst
    have cap (k : ι) : Continuous (fun q : X => g.H k q.2.1) := (g.cH k).comp continuous_snd.fst
    have label : Continuous (fun q : X => q.2.2) := continuous_snd.snd
    filter_upwards [(isOpen_lt now (cap i)).mem_nhds (x := (s,y,a)) hs.2,
      (isOpen_lt now (cap j)).mem_nhds (x := (s,y,a)) (hs.2.trans_le order),
      (now.tendsto (s,y,a)).eventually (Ioi_mem_nhds hs.1),
      (label.tendsto (s,y,a)).eventually (isOpen_Ioo.mem_nhds ha)] with q qi qj qb qa
    exact comm i j _ _ ⟨qb,qi⟩ ⟨qb,qj⟩ _ qa
  exact (Germ.mixed_eventuallyEq dir α germ).eq_of_nhds

theorem error (hw : α.length < M) (v : g.Covered) (i : ι) (y : Angles) :
    |tr v p α y - mixed dir α (p i) (g.H i y,y,(chart v).center y)| ≤ B*|T v y-g.H i y| := by
  have le := le_top v i y
  have a : (chart v).center y ∈ Ioo (-g.R) g.R := (chart v).inside y
  rw [jets.overlap comm hw i (pick v y) y le a]
  exact jets.time_lip hw _ _ a (cap_mem g (pick v y) y) ⟨(g.high' i y).le,le⟩

end Jet

def graphD (v : g.Covered) (y : Angles) : Angles →L[ℝ] X :=
  (fderiv ℝ (T v) y).prod ((ContinuousLinearMap.id ℝ Angles).prod
    (fderiv ℝ (chart v).center y))

namespace Tests
variable (d : Tests h f K C) (v : g.Covered) (clock : ∀ i, ContDiff ℝ 1 (g.H i))

include d clock

theorem trace_deriv (jets : Jet g p M B) (comm : Common g p)
    {α : List Letter} (hw : α.length < M) (y : Angles) :
    HasFDerivAt (tr v p α)
      ((fderiv ℝ (mixed dir α (p (pick v y))) (endpoint v y)).comp (graphD v y)) y := by
  let i := pick v y
  let path (z : Angles) := (g.H i z,z,(chart v).center z)
  have a : (chart v).center y ∈ Ioo (-g.R) g.R := (chart v).inside y
  have c := mixed_regular α (jets i y _ (cap_mem g i y) _ a).1 hw
  have dp : HasFDerivAt path (graphD v y) y := by
    unfold graphD
    rw [(d.tangency v clock y).fderiv]
    exact ((clock i).differentiable le_rfl y).hasFDerivAt.prodMk
      ((hasFDerivAt_id y).prodMk (d.center_diff v clock y).hasFDerivAt)
  have derivative := (c.differentiableAt le_rfl).hasFDerivAt.comp y (f := path) dp
  exact derivative_transfer (u := tr v p α) derivative rfl
    (d.gap v clock y) B (jets.error comm hw v i)

theorem trace_diff (jets : Jet g p M B) (comm : Common g p)
    {α : List Letter} (hw : α.length < M) :
    Differentiable ℝ (tr v p α) :=
  fun y => (d.trace_deriv v clock jets comm hw y).differentiableAt

end Tests
end
end Cusp.FullSine

#print axioms Cusp.FullSine.Tests.trace_deriv

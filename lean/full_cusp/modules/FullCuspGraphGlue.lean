import FullCuspBaseline
import FullCuspNative

/-!
# Continuous mixed derivatives up to the upper graph

A clock is fixed at the point at which continuity is tested. At a nearby
point descend vertically to the lower of the given physical time and the
fixed clock. There the two ambient jets coincide by continuity from the
open overlap. The vertical displacement tends to zero, so one uniform
bound on the next time derivative suffices. No derivative is taken of a
choice of clocks.
-/
namespace Cusp.FullGraph
open Set Filter Cartesian Chain FullAtlas FullAtlas.Cuts FullMixed
open scoped Topology ContDiff
noncomputable section

abbrev Triple (E : Type) := ℝ × E × ℝ
abbrev Word := List (Cartesian.Index 2)

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Cuts ι 2 E} {G : Geometry k} {B C D r : ℝ} {α : Word}
  {P : ι → Coord → Triple E} {ref : Coord → Triple E}

/-- Physical time, transverse angles and amplitude label, in that order.
The three components are position, pulled-back state and spacing. -/
def graph (v : k.Covered) (x : Coord) : Triple E :=
  (pos v 0 x.1 x.2.1 x.2.2, state v 0 x.1 x.2.1 x.2.2, pos v 1 x.1 x.2.1 x.2.2)

def closed (v : k.Covered) (r : ℝ) : Set Coord :=
  {x | x.1 ∈ Icc k.b (T v x.2.1) ∧ x.2.2 ∈ Icc (-r) r}

def inside (v : k.Covered) (r : ℝ) : Set Coord :=
  {x | x.1 ∈ Ioo k.b (T v x.2.1) ∧ x.2.2 ∈ Ioo (-r) r}

/-- The derivatives in this statement are computed on the open strip.
Their continuous representatives on the closed strip are compared with
the derivatives of the plane graph, in the same physical coordinates. -/
def ClosedJets (v : k.Covered) (ref : Coord → Triple E) (r err : ℝ) : Prop :=
  ContDiffOn ℝ 10 (graph v) (inside v r) ∧
  ∃ J : Word → Coord → Triple E, EqOn (J []) (graph v) (closed v r) ∧
    ∀ α, α.length ≤ 10 → ContinuousOn (J α) (closed v r) ∧
      EqOn (J α) (mixed dir α (graph v)) (inside v r) ∧
      ∀ x ∈ closed v r, ‖J α x - mixed dir α ref x‖ ≤ err

/-- Local data on individual clocks. -/
structure Pieces (k : Cuts ι 2 E) (P : ι → Coord → Triple E) (B : ℝ) : Prop where
  value : ∀ i y, ∀ t ∈ Icc k.b (k.H i y), ∀ a ∈ Ioo (-k.R) k.R,
    P i (t,y,a) = (k.P i 0 t y a,k.Q i 0 t y a,k.P i 1 t y a)
  regular : ∀ i y, ∀ t ∈ Icc k.b (k.H i y), ∀ a ∈ Ioo (-k.R) k.R,
    ContDiffAt ℝ 12 (P i) (t,y,a)
  bound : ∀ i y, ∀ t ∈ Icc k.b (k.H i y), ∀ a ∈ Ioo (-k.R) k.R,
    ∀ α : Word, α.length ≤ 11 → ‖mixed dir α (P i) (t,y,a)‖ ≤ B

theorem jet_one {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : Coord} {p : Coord → F} {n : ℕ}
    (h : ContDiffAt ℝ n p x) (hw : α.length < n) :
    ContDiffAt ℝ 1 (mixed dir α p) x := by
  induction α generalizing n p with
  | nil =>
    exact h.of_le (by simpa using
      (Nat.cast_le (α := WithTop ℕ∞)).mpr (show 1 ≤ n by simpa using hw))
  | cons i β ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mixed_cons]
      exact ih ((h.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const)
        (by simp at hw; exact hw)

theorem jet_time {p : Coord → Triple E} {t a : ℝ} {y : Y 2}
    (h : ContDiffAt ℝ 12 p (t,y,a)) (hw : α.length ≤ 10) :
    HasDerivAt (fun u => mixed dir α p (u,y,a))
      (mixed dir (α ++ [none]) p (t,y,a)) t := by
  rw [Embedding.mixed_append]
  have h' : ContDiffAt ℝ (12:ℕ) p (t,y,a) := h
  have reg := jet_one (α := α) h' (by omega)
  have line : HasDerivAt (fun u => (u,y,a)) (dir none) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact (reg.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt _ line

namespace Pieces

variable (p : Pieces k P B)
include p

theorem glued_value (v : k.Covered) (y : Y 2) {t a : ℝ}
    (ht : t ∈ Icc k.b (T v y)) (ha : a ∈ Ioo (-k.R) k.R) :
    graph v (t,y,a) = P (pick v y) (t,y,a) := by
  have ha' := Ioo_subset_Icc_self ha
  rw [graph,pos_eq v _ _ _ ht _ ha',state_eq v _ _ _ ht _ ha',pos_eq v _ _ _ ht _ ha',
      p.value _ _ _ ht _ ha]

theorem meet (i j : ι) (y : Y 2) {t a : ℝ}
    (hi : t ∈ Icc k.b (k.H i y)) (hj : t ∈ Icc k.b (k.H j y))
    (ha : a ∈ Ioo (-k.R) k.R) : P i (t,y,a) = P j (t,y,a) := by
  rw [p.value i y t hi a ha,p.value j y t hj a ha]
  have ha' := Ioo_subset_Icc_self ha
  rw [k.P_eq i j y 0 (by decide) t hi hj a ha',k.Q_eq i j y 0 (by decide) t hi hj a ha',
    k.P_eq i j y 1 (by decide) t hi hj a ha']

theorem germ (v : k.Covered) (i : ι) (y : Y 2) {t a : ℝ}
    (hi : t ∈ Ioo k.b (k.H i y)) (ha : a ∈ Ioo (-k.R) k.R) :
    graph v =ᶠ[𝓝 (t,y,a)] P i := by
  have h : IsOpen {x : Coord | x.1 ∈ Ioo k.b (k.H i x.2.1) ∧ x.2.2 ∈ Ioo (-k.R) k.R} :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst ((k.cH i).comp continuous_snd.fst))).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  filter_upwards [h.mem_nhds (x := (t,y,a)) ⟨hi,ha⟩] with z hz
  have ht' := Ioo_subset_Icc_self hz.1
  have hx : z.1 ∈ Icc k.b (T v z.2.1) := ⟨ht'.1,ht'.2.trans (le_top v i _)⟩
  exact (p.glued_value v _ hx hz.2).trans (p.meet _ _ _ hx ht' hz.2)

theorem overlap (v : k.Covered) (hw : α.length ≤ 10)
    (i j : ι) (y : Y 2) {t a : ℝ}
    (hi : t ∈ Icc k.b (k.H i y)) (hj : t ∈ Icc k.b (k.H j y))
    (ha : a ∈ Ioo (-k.R) k.R) :
    mixed dir α (P i) (t,y,a) = mixed dir α (P j) (t,y,a) := by
  let D := Ioo k.b (min (k.H i y) (k.H j y))
  have clo : t ∈ closure D := by
    dsimp only [D]
    rw [closure_Ioo (lt_min (k.high' i y) (k.high' j y)).ne]
    exact ⟨hi.1,le_min hi.2 hj.2⟩
  haveI : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp clo
  have ti := jet_time (p.regular i y t hi a ha) hw
  have tj := jet_time (p.regular j y t hj a ha) hw
  apply tendsto_nhds_unique_of_eventuallyEq (ti.continuousAt.continuousWithinAt (s := D))
    (tj.continuousAt.continuousWithinAt (s := D))
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hl := lt_min_iff.mp hu.2
  exact (Germ.mixed_eventuallyEq dir α
    ((p.germ v i y ⟨hu.1,hl.1⟩ ha).symm.trans (p.germ v j y ⟨hu.1,hl.2⟩ ha))).eq_of_nhds

theorem time_lip (hw : α.length ≤ 10)
    (i : ι) (y : Y 2) {t u a : ℝ}
    (ht : t ∈ Icc k.b (k.H i y)) (hu : u ∈ Icc k.b (k.H i y))
    (ha : a ∈ Ioo (-k.R) k.R) :
    dist (mixed dir α (P i) (t,y,a)) (mixed dir α (P i) (u,y,a)) ≤ B * dist t u := by
  have rate (z) (hz : z ∈ Icc k.b (k.H i y)) := jet_time (p.regular i y z hz a ha) hw
  have bounded (z) (hz : z ∈ Icc k.b (k.H i y)) :
      ‖deriv (fun r => mixed dir α (P i) (r,y,a)) z‖ ≤ B := by
    rw [(rate z hz).deriv]
    exact p.bound i y z hz a ha _ (by simp; omega)
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_Icc k.b (k.H i y)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (rate z hz).differentiableAt) bounded hu ht


omit p in
def limiting (v : k.Covered) (P : ι → Coord → Triple E) (α : Word) (x : Coord) :=
  mixed dir α (P (pick v x.2.1)) x

theorem continuous_limiting (v : k.Covered) (G : Geometry k) (hw : α.length ≤ 10) :
    ContinuousOn (limiting v P α) (closed v G.r) := by
  intro x hx
  let i := pick v x.2.1
  let t : Coord → ℝ := fun z => min z.1 (k.H i z.2.1)
  let u : Coord → Coord := fun z => (t z,z.2)
  have at_x : t x = x.1 := min_eq_left hx.1.2
  have ux : u x = x := Prod.ext at_x rfl
  have ct : Continuous t := continuous_fst.min ((k.cH i).comp continuous_snd.fst)
  have cu : Continuous u := ct.prodMk continuous_snd
  have hreg : ContDiffAt ℝ (12:ℕ) (P i) x :=
    p.regular i _ _ hx.1 _ (G.restrict hx.2)
  have c : ContinuousAt (mixed dir α (P i)) (u x) := by
    rw [ux]
    exact (jet_one hreg (by omega : α.length < 12)).continuousAt
  have c' := (c.comp (f := u) cu.continuousAt).tendsto
  have d : Tendsto (fun z => B * dist z.1 (t z) +
      dist (mixed dir α (P i) (u z)) (limiting v P α x)) (𝓝 x) (𝓝 0) := by
    have h := (((continuous_fst.dist ct).tendsto x).const_mul B).add
      (c'.dist (tendsto_const_nhds (x := limiting v P α x)))
    simpa only [at_x,ux,Function.comp_apply,limiting,i,dist_self,mul_zero,zero_add] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (d.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  let j := pick v z.2.1
  have ha := G.restrict hz.2
  have lo : k.b ≤ t z := le_min hz.1.1 (k.high' i _).le
  have hi : t z ∈ Icc k.b (k.H i z.2.1) := ⟨lo,min_le_right _ _⟩
  have hj : t z ∈ Icc k.b (k.H j z.2.1) := ⟨lo,(min_le_left _ _).trans hz.1.2⟩
  apply (dist_triangle _ (mixed dir α (P i) (u z)) _).trans
  apply add_le_add _ le_rfl
  change dist (mixed dir α (P j) z) (mixed dir α (P i) (t z,z.2.1,z.2.2)) ≤ _
  rw [p.overlap v hw i j _ hi hj ha]
  exact p.time_lip hw j _ hz.1 hj ha

theorem close (v : k.Covered) (h : PlaneControl G)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (smooth : ContDiff ℝ 12 ref)
    (plane : ∀ i y, ∀ t ∈ Icc k.b (k.H i y), ∀ a ∈ Ioo (-k.R) k.R,
      ∀ α : Word, α.length ≤ 11 → ‖mixed dir α ref (t,y,a)‖ ≤ C)
    (flat : ∀ y, ∀ t ∈ Icc k.b h.Tf, ∀ a ∈ Ioo (-k.R) k.R,
      ∀ α : Word, α.length ≤ 10 →
      ‖mixed dir α (P h.base) (t,y,a) - mixed dir α ref (t,y,a)‖ ≤ D*h.ε)
    (i : ι) (y : Y 2) {t a : ℝ} (ht : t ∈ Icc k.b (k.H i y))
    (ha : a ∈ Ioo (-k.R) k.R) (hw : α.length ≤ 10) :
    ‖mixed dir α (P i) (t,y,a) - mixed dir α ref (t,y,a)‖ ≤
      (D+(B+C)*h.width)*h.ε := by
  have rate (j) (u : ℝ) (hu : u ∈ Icc k.b (k.H j y)) :=
    (jet_time (p.regular j y u hu a ha) hw).sub (jet_time (y := y) (a := a) smooth.contDiffAt hw)
  refine h.transfer (add_nonneg hB hC) y
    (fun j u => mixed dir α (P j) (u,y,a) - mixed dir α ref (u,y,a))
    (fun j u hu => (rate j u hu).continuousAt.continuousWithinAt) ?_
    (fun u hu => flat y u hu a ha α hw) ?_ i ht
  · intro j u hb hu hv
    dsimp only
    rw [p.overlap v hw j h.base y ⟨hb.le,hu.le⟩
      ⟨hb.le,(hv.trans_eq (h.flat _).symm).le⟩ ha]
  · intro j u hu
    have h' := Ioo_subset_Icc_self hu
    have hr := rate j u h'
    have hw' : (α ++ [none]).length ≤ 11 := by simp; omega
    refine ⟨hr.differentiableAt,?_⟩
    rw [hr.deriv]
    exact (norm_sub_le _ _).trans (add_le_add (p.bound j y u h' a ha _ hw')
      (plane j y u h' a ha _ hw'))

theorem closedJets (v : k.Covered) (G : Geometry k)
    (est : ∀ i y, ∀ t ∈ Icc k.b (k.H i y), ∀ a ∈ Ioo (-k.R) k.R,
      ∀ α : Word, α.length ≤ 10 →
      ‖mixed dir α (P i) (t,y,a) - mixed dir α ref (t,y,a)‖ ≤ D) :
    ClosedJets v ref G.r D := by
  refine ⟨?_,limiting v P,?_,?_⟩
  · intro x hx
    have ha := G.restrict (Ioo_subset_Icc_self hx.2)
    have reg := p.regular (pick v x.2.1) _ _ (Ioo_subset_Icc_self hx.1) _ ha
    have h := reg.congr_of_eventuallyEq (p.germ v _ _ hx.1 ha)
    exact (h.of_le (Nat.cast_le.mpr (by decide : 10 ≤ (12:ℕ)))).contDiffWithinAt
  · intro x hx
    exact (p.glued_value v _ hx.1 (G.restrict hx.2)).symm
  intro α hw
  refine ⟨p.continuous_limiting v G hw,?_,?_⟩
  · intro x hx
    exact (Germ.mixed_eventuallyEq dir α
      (p.germ v (pick v x.2.1) _ hx.1 (G.restrict (Ioo_subset_Icc_self hx.2)))).eq_of_nhds.symm
  · intro x hx
    exact est _ _ _ hx.1 _ (G.restrict hx.2) _ hw

end Pieces
end
end Cusp.FullGraph

#print axioms Cusp.FullGraph.Pieces.closedJets
#print axioms Cusp.FullGraph.Pieces.close


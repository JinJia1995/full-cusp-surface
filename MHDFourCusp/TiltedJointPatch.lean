import MHDFourCusp.TiltedJointReach
import Mathlib.Topology.Compactness.Compact

/-!
# Gluing pointwise inverses into a periodic tilted patch

A root is specified only on the closed slab being restarted. At each
point the two ends of the bracket must miss the target. Compactness of
the closed bracket rules out distant competing roots on a neighbourhood;
the local inverse law rules out nearby ones. Consequently even at a
corner of the slab the selected position has the full ambient germ of
the given local inverse. No compatibility of different inverse choices
or continuation of the slab is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace MHDFourCusp.TiltedReach
open Set Filter Topology

/-- The level has been subtracted from the pressure, so a root is a zero. -/
structure Window (X : Type*) where
  lo : X → ℝ
  hi : X → ℝ
  residual : X → ℝ → ℝ

namespace Window
variable {X Y ι : Type*} [TopologicalSpace X] {W : Window X}
    {A : Atlas X Y ι} {x : X} {φ f : X → ℝ} {s t : ℝ}

def Root (W : Window X) (x : X) (a : ℝ) : Prop :=
  a ∈ Ioo (W.lo x) (W.hi x) ∧ W.residual x a = 0

/-- Only the residual and the two walls, not the inverse, are periodic. -/
structure Invariant (W : Window X) (A : Atlas X Y ι) : Prop where
  lo : A.Periodic W.lo
  hi : A.Periodic W.hi
  residual : ∀ j x a, W.residual (A.turn j x) a = W.residual x a

/-- Local inverse data at one point. The last condition is the left
inverse identity near the one physical root, not on the entire bracket. -/
structure Inverse (W : Window X) (x : X) (φ : X → ℝ) : Prop where
  lo : ContinuousAt W.lo x
  hi : ContinuousAt W.hi x
  cont : ContinuousAt φ x
  room : φ x ∈ Ioo (W.lo x) (W.hi x)
  right : ∀ᶠ y in 𝓝 x, W.residual y (φ y) = 0
  closed : ∀ a ∈ Icc (W.lo x) (W.hi x),
    ContinuousAt (Function.uncurry W.residual) (x,a)
  unique : ∀ a ∈ Icc (W.lo x) (W.hi x), W.residual x a = 0 → a = φ x
  left : ∀ᶠ p : X × ℝ in 𝓝 (x,φ x), W.residual p.1 p.2 = 0 → p.2 = φ p.1

/-- Upper semicontinuity of the admissible root set, including at the
two time faces. Continuity is tested only over the central closed fibre. -/
theorem Inverse.near (h : W.Inverse x φ) :
    ∀ᶠ y in 𝓝 x, W.Root y (φ y) ∧ ∀ a, W.Root y a → a = φ y := by
  let K := Icc (W.lo x - 1) (W.hi x + 1)
  let good := {p : X × ℝ | W.Root p.1 p.2 → p.2 = φ p.1}
  have local_good (a : ℝ) : good ∈ 𝓝 (x,a) := by
    have hl := h.lo.comp (f := Prod.fst) (continuousAt_fst (p := (x,a)))
    have hr := h.hi.comp (f := Prod.fst) (continuousAt_fst (p := (x,a)))
    rcases lt_or_ge a (W.lo x) with ha|ha
    · filter_upwards [continuousAt_snd.eventually_lt hl ha] with p hp
      exact fun hu => False.elim (not_le.mpr hp hu.1.1.le)
    rcases lt_or_ge (W.hi x) a with hb|hb
    · filter_upwards [hr.eventually_lt continuousAt_snd hb] with p hp
      exact fun hu => False.elim (not_le.mpr hp hu.1.2.le)
    by_cases he : W.residual x a = 0
    · obtain rfl := h.unique a ⟨ha,hb⟩ he
      filter_upwards [h.left] with p hp
      exact fun hu => hp hu.2
    · filter_upwards [(h.closed a ⟨ha,hb⟩).eventually (isOpen_ne.mem_nhds he)] with p hp
      exact fun hu => False.elim (hp hu.2)
  have cover : ({x} : Set X) ×ˢ K ⊆ interior good := by
    rintro ⟨y,a⟩ ⟨hy,_⟩
    obtain rfl : y = x := hy
    exact mem_interior_iff_mem_nhds.mpr (local_good a)
  obtain ⟨U,V,hU,_,hx,hK,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior cover
  have low : ∀ᶠ y in 𝓝 x, W.lo x - 1 < W.lo y :=
    continuousAt_const.eventually_lt h.lo (sub_lt_self _ zero_lt_one)
  have high : ∀ᶠ y in 𝓝 x, W.hi y < W.hi x + 1 :=
    h.hi.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [hU.mem_nhds (hx (mem_singleton x)),low,high,
    h.lo.eventually_lt h.cont h.room.1,h.cont.eventually_lt h.hi h.room.2,h.right]
    with y hy hl hr hl' hr' he
  refine ⟨⟨⟨hl',hr'⟩,he⟩,?_⟩
  intro a ha
  have haK : a ∈ K := ⟨(hl.trans ha.1.1).le,(ha.1.2.trans hr).le⟩
  have hg : (y,a) ∈ good := interior_subset (hUV ⟨hy,hK haK⟩)
  exact hg ha

/-- The fallback value is never read on a tested germ. Using a fixed
fallback makes periodicity unconditional, including off the slab. -/
def select (W : Window X) (x : X) : ℝ := by
  classical exact if h : ∃ a, W.Root x a then h.choose else 0

theorem select_periodic (h : W.Invariant A) : A.Periodic W.select := by
  classical
  intro j y
  have eq : W.Root (A.turn j y) = W.Root y := by
    funext a
    simp only [Root,h.lo j y,h.hi j y,h.residual j y a]
  unfold select
  rw [eq]

theorem Inverse.germ (h : W.Inverse x φ) : W.select =ᶠ[𝓝 x] φ := by
  classical
  filter_upwards [h.near] with y hy
  have hex : ∃ a, W.Root y a := ⟨_,hy.1⟩
  rw [select,dif_pos hex]
  exact hy.2 _ hex.choose_spec

/-- At the join it is enough that the old value is an interior root.
The chosen inverses need not be periodic or agree off their own germs. -/
theorem patch (hst : s ≤ t) (per : W.Invariant A)
    (join : ∀ z, W.Root (A.point s z) (f (A.point s z)))
    (localInv : ∀ u ∈ Icc s t, ∀ z, ∃ φ, A.test φ u z ∧ W.Inverse (A.point u z) φ) :
    A.Patch f s t := by
  refine ⟨W.select,select_periodic per,?_,?_⟩
  · intro z
    obtain ⟨φ,_,h⟩ := localInv s (left_mem_Icc.mpr hst) z
    exact (h.near.self_of_nhds.2 _ (join z)).trans h.germ.self_of_nhds.symm
  · intro u hu z
    obtain ⟨φ,hφ,h⟩ := localInv u hu z
    exact A.transfer hφ h.germ

end Window
end MHDFourCusp.TiltedReach
end
#print axioms MHDFourCusp.TiltedReach.Window.Inverse.near
#print axioms MHDFourCusp.TiltedReach.Window.patch

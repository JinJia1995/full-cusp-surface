import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Reachable times for a graph clock

An admissible stage is a periodic position on a closed prefix. Different
stages may use different representatives. Only local uniqueness at a
meeting point is used: equality propagates along each label by connectedness.
A cofinal sequence is then pasted in the graph clock, not in physical time.
No regularity of the position at the supremum is requested.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MHDFourCusp.TiltedReach
open Set Filter Topology

/-- The points are in physical coordinates. The section argument is tilted
time. The test can include membership in the actual development and a
gauge identity; it is local in the position, not in the choice of stage. -/
structure Atlas (X Y ι : Type*) [TopologicalSpace X] where
  clock : X → ℝ
  point : ℝ → Y → X
  path : ∀ z, Continuous (fun s => point s z)
  stamp : ∀ s z, clock (point s z) = s
  localClock : ∀ s z, ContinuousAt clock (point s z)
  turn : ι → X → X
  clockTurn : ∀ j x, clock (turn j x) = clock x
  initial : Y → ℝ
  test : (X → ℝ) → ℝ → Y → Prop
  transfer : ∀ {f g s z}, test f s z → g =ᶠ[𝓝 (point s z)] f → test g s z
  regular : ∀ {f s z}, test f s z → ContinuousAt f (point s z)
  meet : ∀ {f g s z}, test f s z → test g s z → f (point s z) = g (point s z) →
    f =ᶠ[𝓝 (point s z)] g

namespace Atlas
variable {X Y ι : Type*} [TopologicalSpace X] {A : Atlas X Y ι}
  {f g : X → ℝ} {a s t H T : ℝ}

def Periodic (A : Atlas X Y ι) (f : X → ℝ) : Prop :=
  ∀ j x, f (A.turn j x) = f x

structure Runs (A : Atlas X Y ι) (f : X → ℝ) (t : ℝ) : Prop where
  periodic : A.Periodic f
  initial : ∀ z, f (A.point 0 z) = A.initial z
  valid : ∀ s ∈ Icc 0 t, ∀ z, A.test f s z

/-- The cap H can be any time strictly beyond the comparison horizon. -/
def times (A : Atlas X Y ι) (H : ℝ) : Set ℝ :=
  {t | t ∈ Icc 0 H ∧ ∃ f, A.Runs f t}

theorem bounded (A : Atlas X Y ι) (H : ℝ) : BddAbove (A.times H) :=
  ⟨H,fun _ h => h.1.2⟩

theorem Runs.restrict (hf : A.Runs f t) (hst : s ≤ t) : A.Runs f s :=
  ⟨hf.periodic,hf.initial,fun _ hu => hf.valid _ (Icc_subset_Icc_right hst hu)⟩

/-- A value at the incoming slice fixes every germ along this label
as long as both representatives pass the local test. -/
theorem Runs.agree (hf : A.Runs f a) (hg : A.Runs g t)
    (hs : s ∈ Icc 0 a) (hst : s ≤ t) (z : Y) : f =ᶠ[𝓝 (A.point s z)] g := by
  let I := Icc (0:ℝ) s
  let p : I → X := fun u => A.point u z
  have hp : Continuous p := (A.path z).comp continuous_subtype_val
  have h₁ (u : I) := hf.valid u (Icc_subset_Icc_right hs.2 u.property) z
  have h₂ (u : I) := hg.valid u (Icc_subset_Icc_right hst u.property) z
  let E : Set I := {u | f (p u) = g (p u)}
  have eq (u : I) (hu : u ∈ E) : f =ᶠ[𝓝 (p u)] g := A.meet (h₁ u) (h₂ u) hu
  have ho : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact (eq u hu).comp_tendsto hp.continuousAt.tendsto
  have cf : Continuous (fun u : I => f (p u)) :=
    continuous_iff_continuousAt.mpr fun u => (A.regular (h₁ u)).comp (f := p) hp.continuousAt
  have cg : Continuous (fun u : I => g (p u)) :=
    continuous_iff_continuousAt.mpr fun u => (A.regular (h₂ u)).comp (f := p) hp.continuousAt
  have hc : IsClosed E := isClosed_eq cf cg
  haveI : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  have hall : E = univ := IsClopen.eq_univ ⟨hc,ho⟩
    ⟨⟨0,left_mem_Icc.mpr hs.1⟩,(hf.initial z).trans (hg.initial z).symm⟩
  exact eq ⟨s,right_mem_Icc.mpr hs.1⟩ (by rw [hall]; trivial)

def switchAt (A : Atlas X Y ι) (s : ℝ) (f g : X → ℝ) (x : X) : ℝ :=
  if A.clock x ≤ s then f x else g x

/-- Only the new part of the chart is prescribed. Agreement of values
at the joining slice suffices to identify all the differentiated germs. -/
theorem Runs.paste (hf : A.Runs f s) (hs : 0 ≤ s) (hst : s ≤ t)
    (hg : A.Periodic g) (hm : ∀ z, f (A.point s z) = g (A.point s z))
    (hv : ∀ u ∈ Icc s t, ∀ z, A.test g u z) :
    A.Runs (A.switchAt s f g) t := by
  refine ⟨?_,?_,?_⟩
  · intro j x
    simp only [switchAt,A.clockTurn,hf.periodic j x,hg j x]
  · intro z
    rw [switchAt,A.stamp,if_pos hs,hf.initial]
  · intro u hu z
    rcases lt_trichotomy u s with h|rfl|h
    · refine A.transfer (hf.valid u ⟨hu.1,h.le⟩ z) ?_
      filter_upwards [(A.localClock u z).eventually_lt continuousAt_const
        ((A.stamp u z).trans_lt h)] with x hx
      exact if_pos hx.le
    · have h₀ := hf.valid u ⟨hs,le_rfl⟩ z
      have he := A.meet h₀ (hv u ⟨le_rfl,hst⟩ z) (hm z)
      refine A.transfer h₀ ?_
      filter_upwards [he] with x hx
      simp only [switchAt,hx,ite_self]
    · refine A.transfer (hv u ⟨h.le,hu.2⟩ z) ?_
      filter_upwards [continuousAt_const.eventually_lt (A.localClock u z)
        (h.trans_eq (A.stamp u z).symm)] with x hx
      exact if_neg (not_le.mpr hx)

private def stable (A : Atlas X Y ι) (σ : ℕ → ℝ) (φ : ℕ → X → ℝ) (x : X) : ℝ := by
  classical exact if h : ∃ n, A.clock x ≤ σ n then φ (Nat.find h) x else 0

private theorem stable_at {σ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hσ : Monotone σ) (step : ∀ n x, A.clock x ≤ σ n → φ (n+1) x = φ n x)
    {x : X} {n : ℕ} (h : A.clock x ≤ σ n) : A.stable σ φ x = φ n x := by
  classical
  have hex : ∃ m, A.clock x ≤ σ m := ⟨n,h⟩
  rw [stable,dif_pos hex]
  have eq (j k : ℕ) (hjk : j ≤ k) (hj : A.clock x ≤ σ j) : φ k x = φ j x := by
    induction k,hjk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (step k x (hj.trans (hσ hk))).trans ih
  exact (eq _ n (Nat.find_min' hex h) (Nat.find_spec hex)).symm

/-- A positive seed and a finite cap give one representative on *all*
strictly shorter prefixes. No advancement or endpoint axiom is needed. -/
theorem maximal (ha : a ∈ Ioc 0 H) (hf : A.Runs f a) :
    let S := A.times H
    let T := sSup S
    S.Nonempty ∧ BddAbove S ∧ T ∈ Ioc 0 H ∧ T ∈ upperBounds S ∧
    ∃ φ, ∀ s ∈ Ico 0 T, A.Runs φ s := by
  classical
  intro S T
  have mem : a ∈ S := ⟨⟨ha.1.le,ha.2⟩,f,hf⟩
  have ne : S.Nonempty := ⟨a,mem⟩
  have bd : BddAbove S := A.bounded H
  have pos : 0 < T := ha.1.trans_le (le_csSup bd mem)
  refine ⟨ne,bd,⟨pos,csSup_le ne (fun _ h => h.1.2)⟩,fun _ h => le_csSup bd h,?_⟩
  obtain ⟨σ,hσ,hmem,hlim⟩ := exists_seq_strictMono_tendsto' pos
  let F (n : ℕ) := {φ : X → ℝ // A.Runs φ (σ n)}
  have get (n : ℕ) : Nonempty (F n) := by
    obtain ⟨v,⟨_,φ,hφ⟩,hv⟩ := exists_lt_of_lt_csSup ne (hmem n).2
    exact ⟨φ,hφ.restrict hv.le⟩
  let src (n : ℕ) : F n := Classical.choice (get n)
  let next (n : ℕ) (p : F n) : F (n+1) :=
    let q := src (n+1)
    have hn := hσ.monotone (Nat.le_succ n)
    have hz : 0 ≤ σ n := (hmem n).1.le
    ⟨A.switchAt (σ n) p q,p.property.paste hz hn q.property.periodic
      (fun z => (p.property.agree q.property ⟨hz,le_rfl⟩ hn z).self_of_nhds)
      (fun _ hu => q.property.valid _ (Icc_subset_Icc_left hz hu))⟩
  let seq : ∀ n, F n := Nat.rec (src 0) next
  let φ : ℕ → X → ℝ := fun n => (seq n).val
  have step (n : ℕ) (x : X) (hx : A.clock x ≤ σ n) : φ (n+1) x = φ n x :=
    if_pos hx
  have per : A.Periodic (A.stable σ φ) := by
    intro j x
    unfold stable
    simp only [A.clockTurn]
    split
    · rename_i h
      exact (seq (Nat.find h)).property.periodic j x
    · rfl
  refine ⟨A.stable σ φ,?_⟩
  intro s hs
  obtain ⟨n,hn⟩ := (hlim.eventually (Ioi_mem_nhds hs.2)).exists
  have eq (u : ℝ) (hu : u ≤ s) (z : Y) : A.stable σ φ =ᶠ[𝓝 (A.point u z)] φ n := by
    have hlt : A.clock (A.point u z) < σ n := (A.stamp u z).trans_lt (hu.trans_lt hn)
    filter_upwards [(A.localClock u z).eventually_lt continuousAt_const hlt] with x hx
    exact stable_at hσ.monotone step hx.le
  exact ⟨per,fun z => (eq 0 hs.1 z).self_of_nhds.trans ((seq n).property.initial z),
    fun u hu z => A.transfer ((seq n).property.valid u (Icc_subset_Icc_right hn.le hu) z)
      (eq u hu.2 z)⟩

/-- A restarted patch need not agree with the old representative away
from the joining section, or have any values prescribed at the old
supremum. Only its local tests and its incoming values are used. -/
def Patch (A : Atlas X Y ι) (f : X → ℝ) (s t : ℝ) : Prop :=
  ∃ g, A.Periodic g ∧ (∀ z, f (A.point s z) = g (A.point s z)) ∧
    ∀ u ∈ Icc s t, ∀ z, A.test g u z

theorem advance (hT : 0 < T) (hH : T < H) (before : ∀ s ∈ Ico 0 T, A.Runs f s)
    {r : ℝ} (hr : 0 < r) (patch : ∀ s ∈ Ioo 0 T, A.Patch f s (s+r)) :
    ∃ v ∈ A.times H, T < v := by
  obtain ⟨s,hs,hsT⟩ := exists_between (max_lt hT (sub_lt_self T hr))
  have hs₀ := (le_max_left _ _).trans_lt hs
  have hv : T < min H (s+r) :=
    lt_min hH ((sub_lt_iff_lt_add).mp ((le_max_right _ _).trans_lt hs))
  obtain ⟨g,hg,hm,hv'⟩ := patch s ⟨hs₀,hsT⟩
  have hrun := (before s ⟨hs₀.le,hsT⟩).paste hs₀.le (le_add_of_nonneg_right hr.le) hg hm hv'
  exact ⟨_,⟨⟨(hT.trans hv).le,min_le_left _ _⟩,_,hrun.restrict (min_le_right _ _)⟩,hv⟩

end Atlas
end MHDFourCusp.TiltedReach
end
#print axioms MHDFourCusp.TiltedReach.Atlas.maximal
#print axioms MHDFourCusp.TiltedReach.Atlas.advance

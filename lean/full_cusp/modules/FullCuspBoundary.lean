import FullCuspAtlas
import FullCuspOverlap
import ZerothUniqueness
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Cusp.FullBoundary

open Set Filter Cartesian FullAtlas MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {E : Type}

/-!
# The causal union and the boundary of a complete incoming chart

The physical problem is posed on the periodic lift. Velocities include the
unit time component. The cone can vary with the state. The two
geometric inputs to comparison are continuity of the causal past as a
set-valued map and smooth causal cutoffs when one entire past lies in
the other domain. Local uniqueness follows from the difference current
for the symmetrized Cartesian system and integration on a fixed box. The overlap
argument below does not assume that either domain contains the past of
every common point. It proves that inclusion in the course of comparison.
-/

def world (n : ℕ) : Set (Space n) := {p | 0 ≤ time n p}

theorem world_nhds {p : Space n} (ht : 0 < time n p) : world n ∈ 𝓝 p :=
  Filter.mem_of_superset ((time n).continuous.continuousAt.eventually (lt_mem_nhds ht))
    (fun q h => show 0 ≤ time n q from le_of_lt h)

/-- Local absolute continuity on a left-open interval, expressed by
recovery from the integral of the derivative on compact subintervals. -/
def LocAC (γ : ℝ → Space n) (a b : ℝ) : Prop :=
  ∀ r s : ℝ, a < r → r ≤ s → s ≤ b →
    IntervalIntegrable (deriv γ) volume r s ∧ γ s - γ r = ∫ t in r..s, deriv γ t

structure Arc (B : E → Set (Space n)) (u : Space n → E)
    (γ : ℝ → Space n) (a b : ℝ) : Prop where
  cont : ContinuousOn γ (Ioc a b)
  time_eq : ∀ t ∈ Ioc a b, time n (γ t) = t
  ac : LocAC γ a b
  speed : ∀ᵐ t : ℝ, t ∈ Ioo a b → deriv γ t ∈ B (u (γ t))

variable {B : E → Set (Space n)} {u v : Space n → E}
  {γ : ℝ → Space n} {a b : ℝ}

theorem Arc.transfer (h : Arc B u γ a b) {r : ℝ} (hr : a ≤ r)
    (agree : ∀ t ∈ Ioc r b, u (γ t) = v (γ t)) : Arc B v γ r b := by
  have sub : Ioc r b ⊆ Ioc a b := fun _ ht => ⟨hr.trans_lt ht.1,ht.2⟩
  refine ⟨h.cont.mono sub,fun t ht => h.time_eq t (sub ht),
    fun c d hc => h.ac c d (hr.trans_lt hc),?_⟩
  filter_upwards [h.speed] with t ht htr
  rw [← agree t ⟨htr.1,htr.2.le⟩]
  exact ht ⟨hr.trans_lt htr.1,htr.2⟩

/-- Every left-open causal segment staying in the domain has an
endpoint in the domain, including when a = 0. -/
def CompletePast (B : E → Set (Space n)) (u : Space n → E)
    (S : Set (Space n)) : Prop :=
  ∀ ⦃γ : ℝ → Space n⦄ ⦃a b : ℝ⦄, 0 ≤ a → a < b → Arc B u γ a b →
    MapsTo γ (Ioc a b) S → ∃ q ∈ S, Tendsto γ (𝓝[>] a) (𝓝 q)

/-- The past includes the endpoint itself, also on the initial slice. -/
def past (B : E → Set (Space n)) (u : Space n → E) (p : Space n) : Set (Space n) :=
  {q | q = p ∨ ∃ γ : ℝ → Space n, ∃ a : ℝ, 0 ≤ a ∧ a < time n p ∧
    γ a = q ∧ γ (time n p) = p ∧ time n (γ a) = a ∧ ContinuousOn γ (Icc a (time n p)) ∧
    Arc B u γ a (time n p)}

theorem self_past (B : E → Set (Space n)) (u : Space n → E) (p : Space n) :
    p ∈ past B u p := Or.inl rfl

theorem past_initial {p : Space n} (ht : time n p = 0) : past B u p = {p} := by
  ext q
  constructor
  · rintro (h|⟨_,_,ha,hab,_⟩)
    · exact h
    · exact False.elim (not_lt_of_ge ha (ht ▸ hab))
  · exact Or.inl

/-- Relative openness is encoded by adjoining the negative half-space. -/
def downstairs (S : Set (Space n)) : Set (Space n) :=
  {p | time n p < 0} ∪ S

theorem omit_neg {S : Set (Space n)} {p : Space n} (ht : 0 ≤ time n p)
    (h : p ∈ downstairs S) : p ∈ S :=
  h.resolve_left (not_lt_of_ge ht)

/-- A last point outside S would admit a limit inside S from its right.
The curve only needs the correct speed for v while it is in S. -/
theorem cannot_exit {S : Set (Space n)} (ho : IsOpen (downstairs S))
    (hc : CompletePast B v S) (ha : 0 ≤ a) (hγ : Arc B u γ a b)
    (cc : ContinuousOn γ (Icc a b)) (ta : time n (γ a) = a) (hb : γ b ∈ S)
    (agree : ∀ t ∈ Ioc a b, γ t ∈ S → u (γ t) = v (γ t)) :
    MapsTo γ (Icc a b) S := by
  have nn : ∀ t ∈ Icc a b, 0 ≤ time n (γ t) := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · rw [← h,ta]
      exact ha
    rw [hγ.time_eq t ⟨h,ht.2⟩]
    exact ha.trans ht.1
  intro t ht
  by_contra hout
  let bad := Icc a b ∩ γ ⁻¹' (downstairs S)ᶜ
  have cp : IsCompact bad := isCompact_Icc.of_isClosed_subset
    (cc.preimage_isClosed_of_isClosed isClosed_Icc ho.isClosed_compl) inter_subset_left
  have hbad : t ∈ bad := ⟨ht,fun hm => hout (omit_neg (nn t ht) hm)⟩
  obtain ⟨c, hcm, upper⟩ := cp.exists_isMaxOn ⟨t,hbad⟩ continuous_id.continuousOn
  have hcb : c < b := lt_of_le_of_ne hcm.1.2 (by
    rintro rfl
    exact hcm.2 (Or.inr hb))
  have tail : MapsTo γ (Ioc c b) S := by
    intro r hr
    have hir : r ∈ Icc a b := ⟨hcm.1.1.trans hr.1.le,hr.2⟩
    apply omit_neg (nn r hir)
    by_contra hout'
    exact not_le_of_gt hr.1 (upper (show r ∈ bad from ⟨hir,hout'⟩))
  have arc := hγ.transfer (v := v) hcm.1.1
    (fun r hr => agree r ⟨hcm.1.1.trans_lt hr.1,hr.2⟩ (tail hr))
  obtain ⟨q,hq,lim⟩ := hc (ha.trans hcm.1.1) hcb arc tail
  have lim' : Tendsto γ (𝓝[>] c) (𝓝 (γ c)) := by
    apply (cc c hcm.1).tendsto.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioc_mem_nhdsGT hcb) (fun _ hr => ⟨hcm.1.1.trans hr.1.le,hr.2⟩)))
  exact hcm.2 (Or.inr ((tendsto_nhds_unique lim lim') ▸ hq))


/-- Agreement where a curve meets the second domain suffices to keep its
whole past inside that domain. -/
theorem past_subset_of_agree {S : Set (Space n)} {p : Space n}
    (ho : IsOpen (downstairs S)) (hc : CompletePast B v S) (hp : p ∈ S)
    (agree : EqOn u v (past B u p ∩ S)) : past B u p ⊆ S := by
  rintro q (rfl|⟨γ,a,ha,hab,rfl,hb,ta,cc,hγ⟩)
  · exact hp
  have htail : ∀ t ∈ Ioc a (time n p), γ t ∈ S → u (γ t) = v (γ t) := by
    intro t ht hs
    apply agree
    refine ⟨?_,hs⟩
    rcases ht.2.eq_or_lt with he|he
    · exact Or.inl (he ▸ hb)
    exact Or.inr ⟨γ,t,ha.trans ht.1.le,he,rfl,hb,hγ.time_eq t ht,
      cc.mono (Icc_subset_Icc_left ht.1.le),hγ.transfer ht.1.le (fun _ _ => rfl)⟩
  exact cannot_exit ho hc ha hγ cc ta (hb.symm ▸ hp) htail (left_mem_Icc.mpr hab.le)

/-- No causal segment can leave a member of a compatible union when
followed backwards. Apply the closed-interval argument starting at each
positive distance from the missing left endpoint. -/
theorem inherit_endpoint {S : Set (Space n)}
    (ho : IsOpen (downstairs S)) (hc : CompletePast B v S)
    (ha : 0 ≤ a) (hab : a < b) (hγ : Arc B u γ a b)
    (hb : γ b ∈ S) (agree : EqOn u v S) :
    ∃ q ∈ S, Tendsto γ (𝓝[>] a) (𝓝 q) := by
  have tail : MapsTo γ (Ioc a b) S := by
    intro r hr
    have sub : Icc r b ⊆ Ioc a b := fun _ ht => ⟨hr.1.trans_le ht.1,ht.2⟩
    exact cannot_exit ho hc (ha.trans hr.1.le)
      (hγ.transfer hr.1.le (fun _ _ => rfl)) (hγ.cont.mono sub)
      (hγ.time_eq r hr) hb (fun _ _ h => agree h) (left_mem_Icc.mpr hr.2)
  exact hc ha hab (hγ.transfer le_rfl (fun _ ht => agree (tail ht))) tail

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A time subgraph is described without choosing a lifetime function.
Relative openness excludes finite upper endpoints. -/
structure Problem (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : E → E →L[ℝ] E
  D : Fin n → E → E →L[ℝ] E
  Ω : Set E
  g : Space n → E
  period : Fin n → ℝ
  B : E → Set (Space n)

def vertical (p : Space n) (s : ℝ) : Space n :=
  event s (longitudinal n p) (transverse p)

@[simp] theorem time_vertical (p : Space n) (s : ℝ) :
    time n (vertical p s) = s := time_event _ _ _

@[simp] theorem vertical_self (p : Space n) : vertical p (time n p) = p :=
  event_coordinates _

theorem continuous_vertical (p : Space n) : Continuous (vertical p) :=
  continuous_event continuous_id continuous_const continuous_const

structure Development (P : Problem n E) where
  dom : Set (Space n)
  sol : Space n → E
  nonneg : dom ⊆ world n
  relative : IsOpen (downstairs dom)
  initial : ∀ p, time n p = 0 → p ∈ dom
  segment : ∀ p ∈ dom, MapsTo (vertical p) (Icc 0 (time n p)) dom
  periodic : ∀ i : Fin n, ∀ p, p + P.period i • e (some i.succ) ∈ dom ↔ p ∈ dom
  shift : ∀ i : Fin n, ∀ p ∈ dom, sol (p + P.period i • e (some i.succ)) = sol p
  safe : MapsTo sol dom P.Ω
  trace : ∀ p, time n p = 0 → sol p = P.g p
  smooth : ∀ p ∈ dom, ContDiffWithinAt ℝ 1 sol (world n) p
  solves : ∀ p ∈ dom, 0 < time n p → equation P.A P.D sol p
  complete : CompletePast P.B sol dom

namespace Development

variable {P : Problem n E} (d : Development P)

theorem near {p : Space n} (hp : p ∈ d.dom) : d.dom ∈ 𝓝[world n] p := by
  rw [← Filter.eventually_mem_set, eventually_nhdsWithin_iff]
  filter_upwards [d.relative.mem_nhds (Or.inr hp)] with q hq hnn
  exact omit_neg hnn hq

theorem nhds_of_pos {p : Space n} (hp : p ∈ d.dom) (ht : 0 < time n p) :
    d.dom ∈ 𝓝 p := by
  have h := d.near hp
  rwa [nhdsWithin_eq_nhds.mpr (world_nhds ht)] at h

theorem contains_past {p : Space n} (hp : p ∈ d.dom) :
    past P.B d.sol p ⊆ d.dom :=
  past_subset_of_agree d.relative d.complete hp (fun _ _ => rfl)

end Development


variable {P : Problem n E}

/-- The upper and lower continuity properties needed from the control
problem. They are separated from classical solvability. -/
structure PastContinuity (d : Development P) : Prop where
  upper : ∀ p ∈ d.dom, ∀ O : Set (Space n), IsOpen O → past P.B d.sol p ⊆ O →
    ∀ᶠ p' in 𝓝[world n] p, past P.B d.sol p' ⊆ O
  lower : ∀ p ∈ d.dom, ∀ q ∈ past P.B d.sol p, ∀ O ∈ 𝓝 q,
    ∀ᶠ p' in 𝓝[world n] p, ∃ q' ∈ past P.B d.sol p', q' ∈ O

/-- Comparison on a single past contained in the second domain. -/
def LocalComparison (d f : Development P) : Prop :=
  ∀ p ∈ d.dom, past P.B d.sol p ⊆ f.dom → EqOn d.sol f.sol (past P.B d.sol p)

def Compatible (P : Problem n E) : Prop :=
  ∀ d f : Development P, EqOn d.sol f.sol (d.dom ∩ f.dom)

theorem past_near (d f : Development P) (h : PastContinuity d)
    (loc : LocalComparison d f) {p : Space n} (hd : p ∈ d.dom) (hf : p ∈ f.dom) :
    ∀ᶠ p' in 𝓝[world n] p,
      (past P.B d.sol p' ⊆ f.dom) = (past P.B d.sol p ⊆ f.dom) := by
  by_cases hk : past P.B d.sol p ⊆ f.dom
  · have hk' : past P.B d.sol p ⊆ downstairs f.dom := fun _ hq => Or.inr (hk hq)
    filter_upwards [h.upper p hd _ f.relative hk',d.near hd] with p' hp' hd'
    exact propext (iff_of_true
      (fun _ hq => omit_neg (d.nonneg (d.contains_past hd' hq)) (hp' hq)) hk)
  have bad : ¬ EqOn d.sol f.sol (past P.B d.sol p ∩ f.dom) :=
    fun he => hk (past_subset_of_agree f.relative f.complete hf he)
  unfold EqOn at bad
  push_neg at bad
  obtain ⟨q,⟨hq,hf'⟩,hne⟩ := bad
  have hd' := d.contains_past hd hq
  have diff := (d.smooth q hd').continuousWithinAt.tendsto.sub
    (f.smooth q hf').continuousWithinAt.tendsto
  have hne' : ∀ᶠ z in 𝓝[world n] q, d.sol z ≠ f.sol z := by
    filter_upwards [diff.eventually_ne (sub_ne_zero.mpr hne)] with z hz
    exact sub_ne_zero.mp hz
  have H := h.lower p hd q hq _ (eventually_nhdsWithin_iff.mp hne')
  filter_upwards [H,d.near hd] with p' hp' hdp'
  obtain ⟨z,hz,hz'⟩ := hp'
  apply propext
  refine iff_of_false (fun hk' => ?_) hk
  exact hz' (d.nonneg (d.contains_past hdp' hz)) (loc p' hdp' hk' hz)

/-- The topological continuation argument along a vertical segment.
In particular, neither a uniform speed bound for the two domains nor a
causal vertical vector is needed. -/
theorem overlap_past (d f : Development P) (h : PastContinuity d)
    (loc : LocalComparison d f) {p : Space n} (hd : p ∈ d.dom) (hf : p ∈ f.dom) :
    past P.B d.sol p ⊆ f.dom ∧ EqOn d.sol f.sol (past P.B d.sol p) := by
  let I := Icc 0 (time n p)
  let z : I → Space n := fun s => vertical p s
  let G : I → Prop := fun s => past P.B d.sol (z s) ⊆ f.dom
  have zd : ∀ s : I, z s ∈ d.dom := fun s => d.segment p hd s.2
  have zf : ∀ s : I, z s ∈ f.dom := fun s => f.segment p hf s.2
  have cz : Continuous z := (continuous_vertical p).comp continuous_subtype_val
  have lc : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have ev := eventually_nhdsWithin_iff.mp (past_near d f h loc (zd s) (zf s))
    filter_upwards [(cz.tendsto s).eventually ev] with r hr
    exact hr (d.nonneg (zd r))
  have tp : 0 ≤ time n p := d.nonneg hd
  let i : I := ⟨0,left_mem_Icc.mpr tp⟩
  let j : I := ⟨time n p,right_mem_Icc.mpr tp⟩
  have it : time n (z i) = 0 := time_vertical _ _
  have hi : G i := by
    change past P.B d.sol (z i) ⊆ f.dom
    rw [past_initial it]
    exact singleton_subset_iff.mpr (zf i)
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hj : G j := (lc.apply_eq_of_preconnectedSpace i j) ▸ hi
  change past P.B d.sol (vertical p (time n p)) ⊆ f.dom at hj
  rw [vertical_self] at hj
  exact ⟨hj,loc p hd hj⟩

theorem compatible_of_comparison (h : ∀ d : Development P, PastContinuity d)
    (loc : ∀ d f : Development P, LocalComparison d f) : Compatible P := by
  intro d f p hp
  exact (overlap_past d f (h d) (loc d f) hp.1 hp.2).2 (self_past _ _ _)


/-- Pointwise union of the domains, prior to choosing a solution. -/
def unionDom (P : Problem n E) : Set (Space n) :=
  {p | ∃ d : Development P, p ∈ d.dom}

def unionSol (P : Problem n E) (p : Space n) : E := by
  classical
  exact if hp : p ∈ unionDom P then (Classical.choose hp).sol p else 0

theorem agrees (h : Compatible P) (d : Development P) :
    EqOn (unionSol P) d.sol d.dom := by
  intro p hp
  have hw : p ∈ unionDom P := ⟨d,hp⟩
  rw [unionSol,dif_pos hw]
  exact h _ d ⟨Classical.choose_spec hw,hp⟩

/-- The nonemptiness witness supplies the initial slice. The other
properties are local except for causal completeness. -/
def greatest (h : Compatible P) (d₀ : Development P) : Development P where
  dom := unionDom P
  sol := unionSol P
  nonneg := by
    rintro p ⟨d,hp⟩
    exact d.nonneg hp
  relative := by
    rw [isOpen_iff_mem_nhds]
    rintro p (hp|⟨d,hp⟩)
    · exact mem_of_superset ((isOpen_lt (time n).continuous continuous_const).mem_nhds hp)
        (fun _ hq => Or.inl hq)
    · apply mem_of_superset (d.relative.mem_nhds (Or.inr hp))
      rintro q (hq|hq)
      · exact Or.inl hq
      · exact Or.inr ⟨d,hq⟩
  initial := fun p hp => ⟨d₀,d₀.initial p hp⟩
  segment := by
    rintro p ⟨d,hp⟩ s hs
    exact ⟨d,d.segment p hp hs⟩
  periodic := by
    intro i p
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨d,(d.periodic i p).mp hd⟩
    · rintro ⟨d,hd⟩
      exact ⟨d,(d.periodic i p).mpr hd⟩
  shift := by
    rintro i p ⟨d,hp⟩
    rw [agrees h d ((d.periodic i p).mpr hp),agrees h d hp,d.shift i p hp]
  safe := by
    rintro p ⟨d,hp⟩
    rw [agrees h d hp]
    exact d.safe hp
  trace := fun p hp => (agrees h d₀ (d₀.initial p hp)).trans (d₀.trace p hp)
  smooth := by
    rintro p ⟨d,hp⟩
    exact (d.smooth p hp).congr_of_eventuallyEq
      (Filter.eventually_of_mem (d.near hp) fun _ hq => agrees h d hq) (agrees h d hp)
  solves := by
    rintro p ⟨d,hp⟩ ht
    have he : unionSol P =ᶠ[𝓝 p] d.sol :=
      Filter.eventually_of_mem (d.nhds_of_pos hp ht) fun _ hq => agrees h d hq
    rw [equation,he.fderiv_eq,he.eq_of_nhds]
    exact d.solves p hp ht
  complete := by
    intro γ a b ha hab hγ hmem
    obtain ⟨d,hb⟩ := hmem (right_mem_Ioc.mpr hab)
    obtain ⟨q,hq,hlim⟩ := inherit_endpoint d.relative d.complete ha hab hγ hb (agrees h d)
    exact ⟨q,⟨d,hq⟩,hlim⟩

def Greatest (d : Development P) : Prop :=
  ∀ f : Development P, f.dom ⊆ d.dom ∧ EqOn d.sol f.sol f.dom

theorem greatest_property (h : Compatible P) (d₀ : Development P) :
    Greatest (greatest h d₀) :=
  fun f => ⟨fun _ hp => ⟨f,hp⟩,agrees h f⟩

theorem greatest_unique {d f : Development P} (hd : Greatest d) (hf : Greatest f) :
    d.dom = f.dom ∧ EqOn d.sol f.sol d.dom :=
  ⟨Subset.antisymm (hf d).1 (hd f).1,(hf d).2.symm⟩

def roof (T : Y n → ℝ) : Set (Space n) := {p | time n p = T (transverse p)}

def below (T : Y n → ℝ) : Set (Space n) :=
  {p | 0 ≤ time n p ∧ time n p < T (transverse p)}

/-- Local C¹ regularity contradicts unbounded incoming derivatives.
No uniform bound on an entire competing development is used. -/
theorem blowup_excludes (d : Development P) {p : Space n} {τ : ℝ}
    (ht : 0 < time n p) (hl : Tendsto γ (𝓝[<] τ) (𝓝 p))
    (hbig : Tendsto (fun s => ‖Chain.directional e (some 0) d.sol (γ s)‖)
      (𝓝[<] τ) atTop) : p ∉ d.dom := by
  intro hp
  have reg := (d.smooth p hp).contDiffAt (world_nhds ht)
  have con := (reg.fderiv_right (m := 0) (by simp)).continuousAt
  have lim := ((con.tendsto.comp hl).eval_const (e (some 0))).norm
  let c := ‖fderiv ℝ d.sol p (e (some 0))‖
  obtain ⟨s,hs,hs'⟩ := ((lim.eventually (gt_mem_nhds (show c < c+1 by linarith))).and
    (hbig.eventually (eventually_gt_atTop (c+1)))).exists
  exact (not_lt_of_gt hs) hs'

/-- For a greatest development the incoming chart on the old subgraph
suffices to put every contact in the topological frontier. -/
theorem contact_frontier (d f : Development P) (hf : Greatest f)
    {T : Y n → ℝ} (pos : ∀ y, 0 < T y) (hd : d.dom = below T)
    (g : Chart d.sol T) (y : Y n) : g.contact y ∈ frontier f.dom := by
  have hpath : ∀ᶠ s in 𝓝[<] (T y), g.path y s ∈ d.dom ∧ 0 < time n (g.path y s) := by
    filter_upwards [Ioo_mem_nhdsLT (pos y)] with s hs
    rw [hd]
    simpa only [Chart.path,below,mem_setOf_eq,time_event,transverse_event]
      using (show (0 ≤ s ∧ s < T y) ∧ 0 < s from ⟨⟨hs.1.le,hs.2⟩,hs.1⟩)
  have in_closure : g.contact y ∈ closure f.dom :=
    mem_closure_of_tendsto (g.path_limit y) (hpath.mono fun _ hs => (hf d).1 hs.1)
  have big : Tendsto (fun s => ‖Chain.directional e (some 0) f.sol (g.path y s)‖)
      (𝓝[<] (T y)) atTop := by
    apply (g.path_blowup y).congr'
    filter_upwards [hpath] with s hs
    have he : f.sol =ᶠ[𝓝 (g.path y s)] d.sol :=
      Filter.eventually_of_mem (d.nhds_of_pos hs.1 hs.2) fun _ hq => (hf d).2 hq
    simp only [Chain.directional,he.fderiv_eq]
  have ht : 0 < time n (g.contact y) := by simpa [Chart.contact] using pos y
  have outside := blowup_excludes f ht (g.path_limit y) big
  exact ⟨in_closure,fun hi => outside (interior_subset hi)⟩

/-- The regular restart input concerns only the complement of the contact
set. It does not assert any boundary or maximality conclusion. -/
def Restart {d : Development P} {T : Y n → ℝ} (g : Chart d.sol T) : Prop :=
  ∀ x y, x ≠ g.location y → ∃ f : Development P, event (T y) x y ∈ f.dom

theorem boundary_of_greatest (d f : Development P) (hf : Greatest f)
    {T : Y n → ℝ} (pos : ∀ y, 0 < T y) (hd : d.dom = below T)
    (g : Chart d.sol T) (regular : Restart (d := d) g) :
    frontier f.dom ∩ roof T = range g.contact := by
  ext p
  constructor
  · rintro ⟨hp,ht⟩
    change time n p = T (transverse p) at ht
    have he : event (T (transverse p)) (longitudinal n p) (transverse p) = p := by
      rw [← ht,event_coordinates]
    by_cases hx : longitudinal n p = g.location (transverse p)
    · exact ⟨transverse p,by rw [Chart.contact,← hx,he]⟩
    obtain ⟨w,hw⟩ := regular _ _ hx
    rw [he] at hw
    have hpos : 0 < time n p := ht.symm ▸ pos (transverse p)
    exact False.elim (hp.2 (mem_interior_iff_mem_nhds.mpr (f.nhds_of_pos ((hf w).1 hw) hpos)))
  · rintro ⟨y,rfl⟩
    exact ⟨contact_frontier d f hf pos hd g y,by simp [roof,Chart.contact]⟩

theorem greatest_and_boundary (d : Development P)
    (hc : ∀ w : Development P, PastContinuity w)
    (loc : ∀ w v : Development P, LocalComparison w v)
    {T : Y n → ℝ} (pos : ∀ y, 0 < T y) (hd : d.dom = below T)
    (g : Chart d.sol T) (regular : Restart (d := d) g) :
    ∃ f : Development P, Greatest f ∧ f.dom = unionDom P ∧
      frontier f.dom ∩ roof T = range g.contact := by
  let h := compatible_of_comparison hc loc
  exact ⟨greatest h d,greatest_property h d,rfl,
    boundary_of_greatest d _ (greatest_property h d) pos hd g regular⟩



section Slope
omit [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bound applies only along this curve. No value of the field at an
unknown exit point is needed to integrate the speed. -/
theorem arc_speed_bound (h : Arc B u γ a b) {M : ℝ}
    (bound : ∀ t ∈ Ioc a b, ∀ w ∈ B (u (γ t)), ‖w‖ ≤ M)
    {r s : ℝ} (hr : a < r) (hrs : r ≤ s) (hs : s ≤ b) :
    dist (γ s) (γ r) ≤ M * (s-r) := by
  have avoid : ∀ᵐ t : ℝ, t ≠ b := by
    rw [ae_iff]
    simpa only [not_ne_iff] using (measure_singleton (μ := volume) b)
  have hderiv : ∀ᵐ t : ℝ, t ∈ uIoc r s → ‖deriv γ t‖ ≤ M := by
    rw [uIoc_of_le hrs]
    filter_upwards [avoid,h.speed] with t ht hv hi
    have ht' : t ∈ Ioo a b := ⟨hr.trans hi.1,lt_of_le_of_ne (hi.2.trans hs) ht⟩
    exact bound t ⟨ht'.1,ht'.2.le⟩ _ (hv ht')
  rw [dist_eq_norm,(h.ac r s hr hrs hs).2]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hrs)] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hderiv

theorem bounded_arc_limit (h : Arc B u γ a b) (hab : a < b) {M : ℝ} (hm : 0 < M)
    (bound : ∀ t ∈ Ioc a b, ∀ w ∈ B (u (γ t)), ‖w‖ ≤ M) :
    ∃ p, Tendsto γ (𝓝[>] a) (𝓝 p) ∧ time n p = a ∧
      dist (γ b) p ≤ M * (b-a) := by
  have cauchy : Cauchy (map γ (𝓝[>] a)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance,?_⟩
    intro ε he
    let d := min b (a + ε/M)
    have had : a < d := lt_min hab (lt_add_of_pos_right _ (div_pos he hm))
    refine ⟨γ '' Ioc a d,image_mem_map (Ioc_mem_nhdsGT had),?_⟩
    have one : ∀ r ∈ Ioc a d, ∀ s ∈ Ioc a d, r ≤ s → dist (γ s) (γ r) < ε := by
      intro r hr s hs hrs
      apply (arc_speed_bound h bound hr.1 hrs (hs.2.trans (min_le_left _ _))).trans_lt
      rw [mul_comm,← lt_div_iff₀ hm]
      linarith only [hr.1,hs.2.trans (min_le_right b (a+ε/M))]
    rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
    rcases le_total s r with hl|hl
    · exact one _ hs _ hr hl
    · rw [dist_comm]
      exact one _ hr _ hs hl
  obtain ⟨p,hlim⟩ := cauchy_map_iff_exists_tendsto.mp cauchy
  have idlim : Tendsto (fun s : ℝ => s) (𝓝[>] a) (𝓝 a) := nhdsWithin_le_nhds
  have time_eq : time n p = a := tendsto_nhds_unique_of_eventuallyEq
    (((time n).continuous.tendsto p).comp hlim) idlim
    (eventually_of_mem (Ioc_mem_nhdsGT hab) fun s hs => h.time_eq s hs)
  refine ⟨p,hlim,time_eq,?_⟩
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hlim)
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub idlim))
  filter_upwards [Ioc_mem_nhdsGT hab] with s hs
  exact arc_speed_bound h bound hs.1 hs.2 le_rfl

/-- Applies both to T(y) and to a local restart with roof T(y)+h(x,y).
The Lipschitz bound uses the norm on the full spacetime lift. -/
theorem complete_below_graph (F : Space n → ℝ) {M L : ℝ}
    (hm : 0 < M) (hl : 0 ≤ L) (small : L*M < 1)
    (slope : ∀ p q, F p - F q ≤ L * dist p q)
    (bound : ∀ p, 0 ≤ time n p → time n p < F p → ∀ w ∈ B (u p), ‖w‖ ≤ M) :
    CompletePast B u {p | 0 ≤ time n p ∧ time n p < F p} := by
  intro γ a b ha hab hγ hmemb
  have speeds : ∀ t ∈ Ioc a b, ∀ w ∈ B (u (γ t)), ‖w‖ ≤ M :=
    fun _ ht => bound _ (hmemb ht).1 (hmemb ht).2
  obtain ⟨q,hq,ht,hdisp⟩ := bounded_arc_limit hγ hab hm speeds
  have endinside := (hmemb (right_mem_Ioc.mpr hab)).2
  rw [hγ.time_eq b (right_mem_Ioc.mpr hab)] at endinside
  have d := (slope (γ b) q).trans (mul_le_mul_of_nonneg_left hdisp hl)
  have hba := mul_lt_mul_of_pos_right small (sub_pos.mpr hab)
  refine ⟨q,?_,hq⟩
  change 0 ≤ time n q ∧ time n q < F q
  rw [ht]
  exact ⟨ha,by linarith only [hba,d,endinside]⟩

theorem complete_incoming {T : Y n → ℝ} {M L : ℝ}
    (hm : 0 < M) (hl : 0 ≤ L) (small : L*M < 1)
    (slope : ∀ p q, T (transverse p) - T (transverse q) ≤ L * dist p q)
    (bound : ∀ p ∈ below T, ∀ w ∈ B (u p), ‖w‖ ≤ M) :
    CompletePast B u (below T) :=
  complete_below_graph (T ∘ transverse) hm hl small slope (fun p hp ht => bound p ⟨hp,ht⟩)

end Slope


section Box

open Strip Chain Reg

def atSlice (s : ℝ) (z : Point n) : Space n :=
  s • e none + spatial n z

@[simp] theorem atSlice_time (s : ℝ) (z : Point n) : time n (atSlice s z) = s := by
  simp [atSlice,Cartesian.time,Cartesian.e]

def position (p : Space n) : Point n := fun j => p (some j)

@[simp] theorem atSlice_pos (s : ℝ) (z : Point n) : position (atSlice s z) = z := by
  ext j
  simp [atSlice,position,Cartesian.e]

@[simp] theorem atSlice_eq (p : Space n) : atSlice (time n p) (position p) = p := by
  ext i
  cases i with
  | none => exact atSlice_time _ _
  | some j => exact congrFun (atSlice_pos _ _) j

/-- The integration is on a fixed box. A smooth spacetime weight has
already been absorbed in both components of the current. We start at
positive time and pass to the initial slice using continuity alone. -/
theorem box_zero {Y : Space n → ℝ} {F : Fin (n+1) → Space n → ℝ}
    {lo up : Point n} (hw : ∀ i, lo i < up i)
    {b H : ℝ} (hb : 0 < b) (hH : 0 ≤ H)
    (reg : ∀ q, time n q ∈ Ioc 0 b →
      ContDiffAt ℝ 1 Y q ∧ (∀ j, ContDiffAt ℝ 1 (F j) q) ∧
      directional e none Y q + ∑ j, directional e (some j) (F j) q ≤ H * Y q)
    (pos : ∀ q, time n q ∈ Ioc 0 b → 0 ≤ Y q)
    (faces : ∀ s ∈ Ioc 0 b, ∀ j z v, StripNorm.cellPair lo up j z v →
      F j (atSlice s z.val) = F j (atSlice s v.val))
    (cont : ContinuousOn Y {q | time n q ∈ Icc 0 b})
    (initial : ∀ q, time n q = 0 → Y q = 0) :
    ∀ z ∈ Icc lo up, Y (atSlice b z) = 0 := by
  let X : ℝ → Icc lo up → Space n := fun s z => atSlice s z.val
  let m := Cell.cellVolume lo up
  let I := fun s => ∫ z, Y (X s z) ∂m
  have cx : Continuous (Function.uncurry X) :=
    (continuous_fst.smul continuous_const).add
      ((spatial n).continuous.comp (continuous_subtype_val.comp continuous_snd))
  have cI : ContinuousOn I (Icc 0 b) := by
    have ch : Continuous (fun q : Icc 0 b × Icc lo up => X q.1.val q.2) :=
      cx.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    have cy := cont.comp_continuous ch (fun q => by
      change time n (atSlice q.1.val q.2.val) ∈ Icc 0 b
      rw [atSlice_time]
      exact q.1.property)
    exact continuousOn_iff_continuous_restrict.mpr
      (StripNorm.continuous_parametric_integral m
        (g := fun (r : Icc 0 b) z => Y (X r z)) cy)
  have estimate : ∀ δ ∈ Ioc 0 b, I b ≤ Real.exp (H * (b-δ)) * I δ := by
    intro δ hδ
    have onbox (s) (hs : s ∈ Icc δ b) (z) : time n (X s z) ∈ Ioc 0 b := by
      rw [show time n (X s z) = s from atSlice_time _ _]
      exact ⟨hδ.1.trans_le hs.1,hs.2⟩
    have fC (s) (hs : s ∈ Icc δ b) (j z) : ContDiffAt ℝ 1 (F j) (X s z) :=
      (reg _ (onbox s hs z)).2.1 j
    refine energy_integral (e := e) (t := none) (σ := some) (a := δ) (b := b)
      (fun s hs z => (reg _ (onbox s hs z)).1) fC cx ?_ ?_ ?_ hH
      (fun s hs z => pos _ (onbox s hs z)) b (right_mem_Icc.mpr hδ.2)
    · intro s _ z
      simpa only [one_smul] using
        (((hasDerivAt_id' s).smul_const (e (n := n) none)).add_const (spatial n z.val))
    · intro s hs
      have hs' := Ico_subset_Icc_self hs
      exact flux_zero (o := s • e none) (L := spatial n) (fun j => (hw j).le)
        (fun _ => rfl) spatial_single (fC s hs') (faces s ⟨hδ.1.trans_le hs'.1,hs'.2⟩)
    · intro s hs z
      exact (reg _ (onbox s (Ico_subset_Icc_self hs) z)).2.2
  have c : ContinuousOn (fun s => Real.exp (H*(b-s))*I s) (Icc 0 b) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).rexp.continuousOn.mul cI
  have lim := (c 0 (left_mem_Icc.mpr hb.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hb))
  have upper := ge_of_tendsto lim (eventually_of_mem (Ioc_mem_nhdsGT hb) estimate)
  have init : I 0 = 0 := by
    have ez : ∀ z, Y (X 0 z) = 0 := fun _ => initial _ (atSlice_time _ _)
    simp only [I,ez,integral_zero]
  rw [init,mul_zero] at upper
  have nz (z : Point n) : 0 ≤ Y (atSlice b z) := pos _ (by simp [hb])
  have cy : Continuous (fun z : Point n => Y (atSlice b z)) :=
    cont.comp_continuous (continuous_const.add (spatial n).continuous)
      (fun z => by simp [hb.le])
  exact cell_zero_of_integral_zero hw cy.continuousOn (fun z _ => nz z)
    (le_antisymm upper (integral_nonneg fun z => nz z.val))

end Box


section Energy

open Strip Chain

theorem Development.cont (d : Development P) : ContinuousOn d.sol d.dom :=
  fun p hp => ((d.smooth p hp).mono d.nonneg).continuousWithinAt

theorem Development.grad_bound (d : Development P) {K : Set (Space n)}
    (cp : IsCompact K) (sub : K ⊆ d.dom) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ K, 0 < time n p → ∀ j : Fin (n+1),
      ‖directional e (some j) d.sol p‖ ≤ L := by
  have uw : UniqueDiffOn ℝ (world n) := by
    apply uniqueDiffOn_convex (convex_halfSpace_ge (time n).isLinear 0)
    exact ⟨event 1 0 0,mem_interior_iff_mem_nhds.mpr (world_nhds (by simp))⟩
  have ud : UniqueDiffOn ℝ d.dom := by
    have he : world n ∩ downstairs d.dom = d.dom :=
      Subset.antisymm (fun _ h => omit_neg h.1 h.2)
        (fun _ h => ⟨d.nonneg h,Or.inr h⟩)
    exact he ▸ uw.inter d.relative
  have hd : ContDiffOn ℝ 1 d.sol d.dom := fun p hp => (d.smooth p hp).mono d.nonneg
  obtain ⟨A,ha⟩ := cp.exists_bound_of_continuousOn
    ((hd.continuousOn_fderivWithin ud le_rfl).mono sub)
  obtain ⟨B,hb⟩ := (isCompact_univ (X := Fin (n+1))).exists_bound_of_continuousOn
    (f := fun j => e (n := n) (some j)) (continuous_of_discreteTopology.continuousOn)
  refine ⟨max A 0 * max B 0,mul_nonneg (le_max_right _ _) (le_max_right _ _),?_⟩
  intro p hp ht j
  have ha' := ha p hp
  rw [fderivWithin_of_mem_nhds (d.nhds_of_pos (sub hp) ht)] at ha'
  exact ((fderiv ℝ d.sol p).le_opNorm _).trans
    (mul_le_mul (ha'.trans (le_max_left _ _)) ((hb j (mem_univ j)).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))

/-- A smooth spacetime cutoff on the lift. The set K is allowed to
touch the initial slice. Only values on the common domain and a
neighborhood of the causal past enter the energy proof. -/
structure Tube (d f : Development P) (p : Space n) where
  K : Set (Space n)
  compact : IsCompact K
  common : K ⊆ d.dom ∩ f.dom
  lo : Point n
  up : Point n
  widths : ∀ i, lo i < up i
  χ : Space n → ℝ
  smooth : ContDiff ℝ 1 χ
  nonneg : ∀ q, 0 ≤ χ q
  covers : ∀ q ∈ past P.B d.sol p, position q ∈ Icc lo up ∧ 0 < χ q
  outside : ∀ q, time n q ∈ Icc 0 (time n p) → q ∉ K → χ =ᶠ[𝓝 q] 0
  faces : ∀ s ∈ Ioc 0 (time n p), ∀ j z v, StripNorm.cellPair lo up j z v →
    χ (atSlice s z.val) = 0 ∧ χ (atSlice s v.val) = 0
  oriented : ∀ q ∈ K, time n q ∈ Ioc 0 (time n p) →
    ∀ w ∈ P.B (d.sol q), fderiv ℝ χ q w ≤ 0

/-- Component zero is longitudinal. -/
def coef (P : Problem n E) (j : Fin (n+1)) : E → E →L[ℝ] E :=
  Fin.cases P.A P.D j

def fluxForm (P : Problem n E) (M : E → LocalEnergy.Form E) (j : Fin (n+1))
    (v : E) : LocalEnergy.Form E := (M v).comp (coef P j v)

def ray (P : Problem n E) (M : E → LocalEnergy.Form E) (v z : E) : Space n :=
  e none + ∑ j : Fin (n+1), (fluxForm P M j v z z / M v z z) • e (some j)

/-- All Rayleigh velocities, with the time component equal to one. -/
def propagation (P : Problem n E) (M : E → LocalEnergy.Form E) (v : E) : Set (Space n) :=
  convexHull ℝ (ray P M v '' {z | z ≠ 0})

theorem ray_mem (M : E → LocalEnergy.Form E) (v : E)
    (wide : propagation P M v ⊆ P.B v) {z : E} (hz : z ≠ 0) :
    ray P M v z ∈ P.B v := wide (subset_convexHull ℝ _ ⟨z,hz,rfl⟩)

theorem coef_equation {q : Space n} (h : equation P.A P.D u q) :
    directional e none u q + ∑ j, coef P j (u q) (directional e (some j) u q) = 0 := by
  rw [Fin.sum_univ_succ,← add_assoc]
  simpa only [coef,Fin.cases_zero,Fin.cases_succ,directional] using
    (show fderiv ℝ u q (e none) + P.A (u q) (fderiv ℝ u q (e (some 0))) +
      ∑ i, P.D i (u q) (fderiv ℝ u q (e (some i.succ))) = 0 from h)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : Problem n V} {M : V → LocalEnergy.Form V}

theorem physical_system (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    {W : Set V} (cp : IsCompact W) (hw : W ⊆ Q.Ω) :
    ∃ S : Reg.System e none some (coef Q) M (fluxForm Q M) 0 0, S.W = W := by
  have hc (j) (v) (h : v ∈ W) : ContDiffAt ℝ ∞ (coef Q j) v := by
    cases j using Fin.cases with
    | zero => simpa only [coef,Fin.cases_zero] using sys.longitudinal v (hw h)
    | succ i => simpa only [coef,Fin.cases_succ] using sys.transverse i v (hw h)
  have hf (j) (v) (h : v ∈ W) (x z : V) :
      fluxForm Q M j v x z = M v x (coef Q j v z) := by
    change M v (coef Q j v x) z = _
    cases j using Fin.cases with
    | zero => simpa only [coef,Fin.cases_zero] using sys.adjA v (hw h) x z
    | succ i => simpa only [coef,Fin.cases_succ] using sys.adjD i v (hw h) x z
  obtain ⟨l,r,hl,hr,metric⟩ := Reg.compact_metric (B := M) cp
    (fun v h => sys.metric v (hw h)) (fun v h => sys.positive v (hw h))
  refine ⟨⟨W,cp,by decide,fun _ => by simp,0,le_rfl,l,r,hl,hr,hc,
    fun v h => sys.metric v (hw h),?_,fun v h => sys.symmetry v (hw h),?_,hf,metric⟩,rfl⟩
  · intro j v h
    exact (sys.metric v (hw h)).clm_comp ((hc j v h).of_le (by simp))
  · intro j v h x z
    exact (hf _ _ h x z).trans (sys.symmetry v (hw h) x _)


/-- A sign for the derivative in every cone direction gives the sign of
the term in which the derivative falls on the weight. -/
theorem oriented_term (P : Problem n E) (M : E → LocalEnergy.Form E)
    (v z : E) (Dχ : Space n →L[ℝ] ℝ) (pos : ∀ a, a ≠ 0 → 0 < M v a a)
    (wide : propagation P M v ⊆ P.B v) (sign : ∀ w ∈ P.B v, Dχ w ≤ 0) :
    M v z z * Dχ (e none) +
      ∑ j, fluxForm P M j v z z * Dχ (e (some j)) ≤ 0 := by
  by_cases hz : z = 0
  · simp [hz]
  have hp := pos _ hz
  have H := mul_nonpos_of_nonneg_of_nonpos hp.le (sign _ (ray_mem M v wide hz))
  rw [ray,map_add,map_sum,mul_add,Finset.mul_sum] at H
  simp only [map_smul,smul_eq_mul] at H
  convert H using 2
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem weighted_divergence {Y χ : Space n → ℝ} {F : Fin (n+1) → Space n → ℝ}
    {q : Space n} {H : ℝ} (cy : ContDiffAt ℝ 1 Y q)
    (cf : ∀ j, ContDiffAt ℝ 1 (F j) q) (cw : ContDiffAt ℝ 1 χ q)
    (nn : 0 ≤ χ q)
    (energy : directional e none Y q + ∑ j, directional e (some j) (F j) q ≤ H * Y q)
    (sign : Y q * directional e none χ q +
      ∑ j, F j q * directional e (some j) χ q ≤ 0) :
    directional e none (χ * Y) q + ∑ j, directional e (some j) (χ * F j) q ≤
      H * (χ * Y) q := by
  have product (f : Space n → ℝ) (i : Index n) (hf : ContDiffAt ℝ 1 f q) :
      directional e i (χ * f) q =
      χ q * directional e i f q + f q * directional e i χ q := by
    change fderiv ℝ (fun p => χ p * f p) q (e i) = _
    rw [fderiv_mul (cw.differentiableAt le_rfl) (hf.differentiableAt le_rfl)]
    rfl
  rw [product _ _ cy,Finset.sum_congr rfl (fun j _ => product _ (some j) (cf j)),
    Finset.sum_add_distrib,← Finset.mul_sum,Pi.mul_apply]
  linarith only [mul_le_mul_of_nonneg_left energy nn,sign]

theorem vanish_outside {χ : Space n → ℝ} {q : Space n} (hχ : χ =ᶠ[𝓝 q] 0)
    (Y : Space n → ℝ) : χ * Y =ᶠ[𝓝 q] 0 := by
  filter_upwards [hχ] with p hp
  simp [hp]

theorem weighted_regular_zero {χ Y : Space n → ℝ} {F : Fin (n+1) → Space n → ℝ}
    {q : Space n} {H : ℝ} (hχ : χ =ᶠ[𝓝 q] 0) :
    ContDiffAt ℝ 1 (χ * Y) q ∧ (∀ j, ContDiffAt ℝ 1 (χ * F j) q) ∧
    directional e none (χ * Y) q + ∑ j, directional e (some j) (χ * F j) q ≤
      H * (χ * Y) q := by
  have cz : ContDiffAt ℝ 1 (0 : Space n → ℝ) q := contDiffAt_const
  refine ⟨cz.congr_of_eventuallyEq (vanish_outside hχ Y),
    fun j => cz.congr_of_eventuallyEq (vanish_outside hχ (F j)),?_⟩
  have der (f : Space n → ℝ) (i) : directional e i (χ * f) q = 0 := by
    rw [directional,(vanish_outside hχ f).fderiv_eq]
    simp
  simp only [der,(vanish_outside hχ Y).eq_of_nhds,Pi.zero_apply,
    Finset.sum_const_zero,add_zero,mul_zero,le_refl]

theorem past_time {d : Development P} {q p : Space n} (hq : q ∈ past P.B d.sol p) :
    time n q ≤ time n p := by
  rcases hq with rfl|⟨_,_,_,ht,rfl,_,he,_⟩
  · exact le_rfl
  exact he.le.trans ht.le


set_option maxHeartbeats 1800000 in
/-- Local uniqueness on a common past via the physical difference
current. Only the compact support of the spacetime cutoff enters the
coefficient and gradient bounds. The integration is over the periodic
lift, with zero flux on the boundary of a sufficiently large box. -/
theorem compare_tube (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (wide : ∀ v ∈ Q.Ω, propagation Q M v ⊆ Q.B v)
    (d f : Development Q) {p : Space n} (hp : p ∈ d.dom)
    (w : Tube d f p) : EqOn d.sol f.sol (past Q.B d.sol p) := by
  have kd : w.K ⊆ d.dom := w.common.trans inter_subset_left
  have kf : w.K ⊆ f.dom := w.common.trans inter_subset_right
  let W := d.sol '' w.K ∪ f.sol '' w.K
  have comp : IsCompact W :=
    (w.compact.image_of_continuousOn (d.cont.mono kd)).union
      (w.compact.image_of_continuousOn (f.cont.mono kf))
  have safe : W ⊆ Q.Ω := by
    rintro _ (⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)
    · exact d.safe (kd hq)
    · exact f.safe (kf hq)
  obtain ⟨S,hW⟩ := physical_system sys comp safe
  obtain ⟨L,hl,du⟩ := d.grad_bound w.compact kd
  obtain ⟨R,_,dv⟩ := f.grad_bound w.compact kf
  obtain ⟨H,hn,current⟩ := zeroth_current S (max L R) (hl.trans (le_max_left _ _))
  let z := fun q => d.sol q - f.sol q
  let Y := fun q => M (d.sol q) (z q) (z q)
  let F := fun j q => fluxForm Q M j (d.sol q) (z q) (z q)
  have regular (q) (ht : time n q ∈ Ioc 0 (time n p)) :
      ContDiffAt ℝ 1 (w.χ * Y) q ∧ (∀ j, ContDiffAt ℝ 1 (w.χ * F j) q) ∧
      directional e none (w.χ * Y) q + ∑ j, directional e (some j) (w.χ * F j) q ≤
        H * (w.χ * Y) q := by
    by_cases hq : q ∈ w.K
    · have cd := (d.smooth q (kd hq)).contDiffAt (world_nhds ht.1)
      have cf := (f.smooth q (kf hq)).contDiffAt (world_nhds ht.1)
      have hd : d.sol q ∈ S.W := by rw [hW]; exact Or.inl ⟨q,hq,rfl⟩
      have hf : f.sol q ∈ S.W := by rw [hW]; exact Or.inr ⟨q,hq,rfl⟩
      obtain ⟨cy,cp,ineq⟩ := current d.sol f.sol q cd cf hd hf
        (coef_equation (P := Q) (d.solves _ (kd hq) ht.1))
        (coef_equation (P := Q) (f.solves _ (kf hq) ht.1))
        (fun j => (du q hq ht.1 j).trans (le_max_left _ _))
        (fun j => (dv q hq ht.1 j).trans (le_max_right _ _))
      have inside := d.safe (kd hq)
      have sign := oriented_term Q M (d.sol q) (z q) (fderiv ℝ w.χ q)
        (sys.positive _ inside) (wide _ inside) (w.oriented q hq ht)
      exact ⟨w.smooth.contDiffAt.mul cy,fun j => w.smooth.contDiffAt.mul (cp j),
        weighted_divergence (Y := Y) (F := F) cy cp w.smooth.contDiffAt
          (w.nonneg q) ineq sign⟩
    exact weighted_regular_zero (w.outside q (Ioc_subset_Icc_self ht) hq)
  have pos (q) (ht : time n q ∈ Ioc 0 (time n p)) : 0 ≤ (w.χ * Y) q := by
    by_cases hq : q ∈ w.K
    · apply mul_nonneg (w.nonneg q)
      by_cases hz : z q = 0
      · simp [Y,hz]
      exact (sys.positive _ (d.safe (kd hq)) _ hz).le
    exact (vanish_outside (w.outside q (Ioc_subset_Icc_self ht) hq) Y).eq_of_nhds.ge
  have init (q) (ht : time n q = 0) : (w.χ * Y) q = 0 := by
    simp [Y,z,d.trace q ht,f.trace q ht]
  have cont : ContinuousOn (w.χ * Y) {q | time n q ∈ Icc 0 (time n p)} := by
    intro q ht
    by_cases hq : q ∈ w.K
    · have hd := d.smooth q (kd hq)
      have hz := hd.sub (f.smooth q (kf hq))
      have cm := (sys.metric _ (d.safe (kd hq))).comp_contDiffWithinAt q hd
      have cy : ContDiffWithinAt ℝ 1 Y (world n) q :=
        (cm.clm_apply hz).clm_apply hz
      exact (w.smooth.continuous.continuousWithinAt.mul
        (cy.continuousWithinAt.mono (fun _ h => h.1)))
    exact (continuousAt_const.congr_of_eventuallyEq
      (vanish_outside (w.outside q ht hq) Y)).continuousWithinAt
  intro q hq
  have hd := d.contains_past hp hq
  have ht : 0 ≤ time n q := d.nonneg hd
  rcases ht.eq_or_lt with ht0|ht0
  · exact (d.trace q ht0.symm).trans (f.trace q ht0.symm).symm
  have t := past_time (d := d) hq
  have step (x : Space n) (hx : time n x ∈ Ioc 0 (time n q)) :
      time n x ∈ Ioc 0 (time n p) := ⟨hx.1,hx.2.trans t⟩
  have endzero := box_zero (Y := w.χ * Y) (F := fun j => w.χ * F j) w.widths ht0 hn
    (fun x hx => regular x (step x hx)) (fun x hx => pos x (step x hx))
    (fun s hs j a b hp' => by
      have hh := w.faces s ⟨hs.1,hs.2.trans t⟩ j a b hp'
      simp only [Pi.mul_apply,hh.1,hh.2,zero_mul])
    (cont.mono (fun _ hx => ⟨hx.1,hx.2.trans t⟩)) init
  obtain ⟨here,hpos⟩ := w.covers q hq
  have ez := endzero _ here
  rw [atSlice_eq] at ez
  by_contra hne
  have hy : 0 < Y q := sys.positive _ (d.safe hd) _ (sub_ne_zero.mpr hne)
  exact (mul_pos hpos hy).ne' ez

def SmoothTubes (Q : Problem n V) : Prop :=
  ∀ (d f : Development Q) (p : Space n), p ∈ d.dom → past Q.B d.sol p ⊆ f.dom →
    Nonempty (Tube d f p)

theorem comparison_of_tubes (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (wide : ∀ v ∈ Q.Ω, propagation Q M v ⊆ Q.B v)
    (tubes : SmoothTubes Q) (d f : Development Q) : LocalComparison d f := by
  intro p hp h
  obtain ⟨w⟩ := tubes d f p hp h
  exact compare_tube sys wide d f hp w

theorem physical_overlap (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (wide : ∀ v ∈ Q.Ω, propagation Q M v ⊆ Q.B v)
    (hc : ∀ d : Development Q, PastContinuity d) (tubes : SmoothTubes Q) : Compatible Q :=
  compatible_of_comparison hc (comparison_of_tubes sys wide tubes)

theorem physical_boundary (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (wide : ∀ v ∈ Q.Ω, propagation Q M v ⊆ Q.B v)
    (hc : ∀ d : Development Q, PastContinuity d) (tubes : SmoothTubes Q)
    (d : Development Q) {T : Y n → ℝ} (pos : ∀ y, 0 < T y) (hd : d.dom = below T)
    (g : Chart d.sol T) (regular : Restart (d := d) g) :
    ∃ f : Development Q, Greatest f ∧ f.dom = unionDom Q ∧
      frontier f.dom ∩ roof T = range g.contact :=
  greatest_and_boundary d hc (comparison_of_tubes sys wide tubes) pos hd g regular


end Energy

section FixedCone

open Strip Chain

/-- Keep the same physical matrices, data and periods. Bound the range
by K and allow all spacetime velocities of norm at most ν. The clock
condition in Arc fixes the time velocity to one. -/
def fixedCone (P : Problem n E) (K : Set E) (ν : ℝ) : Problem n E :=
  {P with Ω := K, B := fun _ => {w | ‖w‖ ≤ ν}}

variable {K : Set E} {ν : ℝ}

/-- A past-complete domain for the fixed cone contains the whole closed
backward cone from each of its points, by testing the straight segments. -/
theorem fixed_contains (d : Development (fixedCone P K ν))
    {p q : Space n} (hp : p ∈ d.dom) (hq : 0 ≤ time n q)
    (lt : time n q < time n p) (h : dist p q ≤ ν * (time n p-time n q)) :
    q ∈ d.dom := by
  let r := time n p-time n q
  have hr : 0 < r := sub_pos.mpr lt
  let w := r⁻¹ • (p-q)
  have speed : ‖w‖ ≤ ν := by
    rw [show w = r⁻¹ • (p-q) from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,← dist_eq_norm,mul_comm]
    exact h
  have tw : time n w = 1 := by
    rw [show w = r⁻¹ • (p-q) from rfl,map_smul,map_sub,smul_eq_mul]
    exact inv_mul_cancel₀ hr.ne'
  let γ := fun s : ℝ => q + (s-time n q) • w
  have deriv' (t) : HasDerivAt γ w t := by
    simpa only [one_smul] using
      ((((hasDerivAt_id' t).sub_const (time n q)).smul_const w).const_add q)
  have dg : deriv γ = fun _ => w := funext fun t => (deriv' t).deriv
  have cg : Continuous γ := continuous_iff_continuousAt.mpr fun t => (deriv' t).continuousAt
  have tg (t) : time n (γ t) = t := by simp [γ,tw]
  have last : γ (time n p) = p := by
    change q + r • (r⁻¹ • (p-q)) = p
    rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
  apply d.contains_past hp
  refine Or.inr ⟨γ,time n q,hq,lt,by simp [γ],last,tg _,cg.continuousOn,
    cg.continuousOn,fun t _ => tg t,?_,?_⟩
  · intro a b _ _ _
    rw [dg]
    refine ⟨intervalIntegrable_const,?_⟩
    rw [intervalIntegral.integral_const]
    simp only [γ,add_sub_add_left_eq_sub,← sub_smul,sub_sub_sub_cancel_right]
  · exact Eventually.of_forall fun t _ => by rw [dg]; exact speed

theorem fixed_block (hn : 1 ≤ ν) (d f : Development (fixedCone P K ν))
    {p : Space n} (hp : p ∈ d.dom ∩ f.dom) (ht : 0 < time n p) :
    ∃ l r : Point n,
      (∀ i, l i + ν*time n p < Overlap.π i p ∧ Overlap.π i p < r i - ν*time n p) ∧
      Overlap.block l r ν (time n p) ⊆ d.dom ∩ f.dom := by
  have inside := inter_mem (d.nhds_of_pos hp.1 ht) (f.nhds_of_pos hp.2 ht)
  have lim : Tendsto (vertical p) (𝓝[>] (time n p)) (𝓝 p) := by
    simpa only [vertical_self] using
      ((continuous_vertical p).tendsto (time n p)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (time n p)))
  obtain ⟨s,hs,hps⟩ := ((eventually_mem_nhdsWithin (s := Ioi (time n p))).and
    (lim.eventually inside)).exists
  have hts : time n p < s := hs
  let l := fun i => Overlap.π i p - ν*s
  let r := fun i => Overlap.π i p + ν*s
  have hv : 0 < ν := zero_lt_one.trans_le hn
  refine ⟨l,r,fun i => ?_,?_⟩
  · dsimp only [l,r]
    constructor <;> linarith only [mul_lt_mul_of_pos_left hts hv]
  intro q hq
  have tq : time n q ∈ Icc 0 (time n p) := hq.1
  have lower := tq.2.trans_lt hts
  have lt : time n q < time n (vertical p s) := by rwa [time_vertical]
  have distb : dist (vertical p s) q ≤ ν * (time n (vertical p s)-time n q) := by
    rw [time_vertical]
    apply (dist_pi_le_iff (mul_nonneg hv.le (sub_nonneg.mpr lower.le))).mpr
    intro i
    cases i with
    | none =>
      change dist (time n (vertical p s)) (time n q) ≤ _
      rw [time_vertical,Real.dist_eq,abs_of_pos (sub_pos.mpr lower)]
      exact le_mul_of_one_le_left (sub_nonneg.mpr lower.le) hn
    | some j =>
      have hcoord : vertical p s (some j) = p (some j) := by
        cases j using Fin.cases with
        | zero => exact long_event _ _ _
        | succ j => exact congrFun (transverse_event _ _ _) j
      rw [hcoord,Real.dist_eq,abs_le]
      change -(ν*(s-time n q)) ≤ Overlap.π j p - Overlap.π j q ∧
        Overlap.π j p - Overlap.π j q ≤ ν*(s-time n q)
      have hi := hq.2 j
      dsimp only [l,r] at hi
      constructor <;> linarith only [hi.1,hi.2]
  exact ⟨fixed_contains d hps.1 tq.1 lt distb,fixed_contains f hps.2 tq.1 lt distb⟩


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : Problem n V} {M : V → LocalEnergy.Form V} {W : Set V}

def SpeedBound (Q : Problem n V) (M : V → LocalEnergy.Form V) (W : Set V) (ν : ℝ) : Prop :=
  ∀ j, ∀ v ∈ W, ∀ z, |fluxForm Q M j v z z| ≤ ν * M v z z

theorem fixed_speed (sys : Branch.Symmetric Q.A Q.D M Q.Ω) (cp : IsCompact W)
    (safe : W ⊆ Q.Ω) : ∃ ν : ℝ, 1 ≤ ν ∧ SpeedBound Q M W ν := by
  obtain ⟨S,hS⟩ := physical_system sys cp safe
  choose c _ speed using S.speed_exists
  obtain ⟨R,hR⟩ := Finite.exists_le c
  refine ⟨max R 1,le_max_right _ _,?_⟩
  intro j v hv z
  have hs : v ∈ S.W := hS.symm ▸ hv
  have nn := (mul_nonneg S.pos.le (sq_nonneg ‖z‖)).trans (S.metric v hs z).1
  exact (speed j v hs z).trans
    (mul_le_mul_of_nonneg_right ((hR j).trans (le_max_left _ _)) nn)

omit [FiniteDimensional ℝ V] in
theorem contains_propagation (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (safe : W ⊆ Q.Ω) (hn : 1 ≤ ν) (speed : SpeedBound Q M W ν) :
    ∀ v ∈ W, propagation Q M v ⊆ (fixedCone Q W ν).B v := by
  intro v hv
  have convex : Convex ℝ {w : Space n | ‖w‖ ≤ ν} := by
    simpa only [Metric.closedBall,dist_zero_right] using
      convex_closedBall (0 : Space n) ν
  apply convexHull_min _ convex
  rintro _ ⟨z,hz,rfl⟩
  have pos := sys.positive _ (safe hv) z hz
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hn)).mpr
  intro i
  cases i with
  | none => simpa [ray,Cartesian.e,Finset.sum_apply] using hn
  | some j =>
    have he : ray Q M v z (some j) = fluxForm Q M j v z z / M v z z := by
      simp [ray,Cartesian.e,Finset.sum_apply,Pi.single_apply]
    rw [he,Real.norm_eq_abs,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact speed _ _ hv _

set_option maxHeartbeats 1400000 in
/-- The fixed cone provides the entire comparison region. There is no
regularity or compactness assumption on a variable family of pasts. -/
theorem fixed_overlap (sys : Branch.Symmetric Q.A Q.D M Q.Ω) (cp : IsCompact W)
    (safe : W ⊆ Q.Ω) (hn : 1 ≤ ν) (speed : SpeedBound Q M W ν) :
    Compatible (fixedCone Q W ν) := by
  intro d f p hp
  have hp0 : 0 ≤ time n p := d.nonneg hp.1
  rcases hp0.eq_or_lt with he|ht
  · exact (d.trace p he.symm).trans (f.trace p he.symm).symm
  obtain ⟨l,r,inside,incl⟩ := fixed_block hn d f hp ht
  have hv : 0 ≤ ν := zero_le_one.trans hn
  have compact := Overlap.compact_block (l := l) (r := r) hv (time n p)
  obtain ⟨a,ha,du⟩ := d.grad_bound compact (incl.trans inter_subset_left)
  obtain ⟨b,_,dv⟩ := f.grad_bound compact (incl.trans inter_subset_right)
  obtain ⟨S,hW⟩ := physical_system sys cp safe
  obtain ⟨H,hnn,current⟩ := zeroth_current S (max a b) (ha.trans (le_max_left _ _))
  let Z := Overlap.block l r ν (time n p)
  let z := fun q => d.sol q - f.sol q
  let Y := fun q => M (d.sol q) (z q) (z q)
  let F := fun j q => fluxForm Q M j (d.sol q) (z q) (z q)
  have cur (q) (hq : q ∈ Z) (hqt : 0 < time n q) :
      Overlap.Current some ν H Y F q := by
    obtain ⟨hd,hf⟩ := incl hq
    have cd := (d.smooth _ hd).contDiffAt (world_nhds hqt)
    have cf := (f.smooth _ hf).contDiffAt (world_nhds hqt)
    have rd : d.sol q ∈ S.W := by rw [hW]; exact d.safe hd
    have rf : f.sol q ∈ S.W := by rw [hW]; exact f.safe hf
    obtain ⟨cy,cf',ineq⟩ := current d.sol f.sol q cd cf rd rf
      (coef_equation (P := Q) (d.solves _ hd hqt))
      (coef_equation (P := Q) (f.solves _ hf hqt))
      (fun j => (du q hq hqt j).trans (le_max_left _ _))
      (fun j => (dv q hq hqt j).trans (le_max_right _ _))
    have ny := (mul_nonneg S.pos.le (sq_nonneg _)).trans (S.metric _ rd (z q)).1
    exact ⟨cy,cf',ny,fun j => speed j _ (d.safe hd) _,ineq⟩
  have cont : ContinuousOn Y Z := by
    have cd := d.cont.mono (incl.trans inter_subset_left)
    have cf := f.cont.mono (incl.trans inter_subset_right)
    have cm : ContinuousOn (M ∘ d.sol) Z :=
      (show ContinuousOn M Q.Ω from fun v hv =>
        (sys.metric _ hv).continuousAt.continuousWithinAt).comp cd
          (fun _ hq => safe (d.safe (incl hq).1))
    exact (cm.clm_apply (cd.sub cf)).clm_apply (cd.sub cf)
  have initial (x) (_ : x ∈ Z) (hx : time n x = 0) : Y x = 0 := by
    simp [Y,z,d.trace x hx,f.trace x hx]
  have vanish := Overlap.zero_density ht hv hnn
    (fun j => (inside j).1.trans (inside j).2) spatial_single cur cont initial p rfl inside
  by_contra hne
  exact (sys.positive _ (safe (d.safe hp.1)) _ (sub_ne_zero.mpr hne)).ne' vanish

theorem fixed_greatest (sys : Branch.Symmetric Q.A Q.D M Q.Ω) (cp : IsCompact W)
    (safe : W ⊆ Q.Ω) :
    ∃ ν : ℝ, 1 ≤ ν ∧ (∀ v ∈ W, propagation Q M v ⊆ (fixedCone Q W ν).B v) ∧
      Compatible (fixedCone Q W ν) ∧
      ∀ _ : Development (fixedCone Q W ν),
        ∃ f : Development (fixedCone Q W ν), Greatest f ∧ f.dom = unionDom (fixedCone Q W ν) := by
  obtain ⟨ν,hn,speed⟩ := fixed_speed sys cp safe
  have h := fixed_overlap sys cp safe hn speed
  exact ⟨ν,hn,contains_propagation sys safe hn speed,h,fun d =>
    ⟨greatest h d,greatest_property h d,rfl⟩⟩

theorem fixed_boundary (sys : Branch.Symmetric Q.A Q.D M Q.Ω) (cp : IsCompact W)
    (safe : W ⊆ Q.Ω) (hn : 1 ≤ ν) (speed : SpeedBound Q M W ν)
    (d : Development (fixedCone Q W ν)) {T : Y n → ℝ} (pos : ∀ y, 0 < T y)
    (hd : d.dom = below T) (g : Chart d.sol T) (regular : Restart (d := d) g) :
    ∃ f : Development (fixedCone Q W ν), Greatest f ∧ f.dom = unionDom (fixedCone Q W ν) ∧
      frontier f.dom ∩ roof T = range g.contact := by
  let h := fixed_overlap sys cp safe hn speed
  exact ⟨greatest h d,greatest_property h d,rfl,
    boundary_of_greatest d _ (greatest_property h d) pos hd g regular⟩


/-!
## Restricting a local restart to the fixed-cone class

For a region S, retain exactly the points whose backward cones can
be enlarged by a positive spatial margin inside S. This avoids any
choice of a new global roof function for a local extension.
-/

def core (ν : ℝ) (S : Set (Space n)) : Set (Space n) :=
  {p | 0 ≤ time n p ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ q : Space n, 0 ≤ time n q →
    dist p q ≤ ν * (time n p - time n q) + δ → q ∈ S}

variable {S : Set (Space n)} {p q : Space n}

theorem core_sub : core ν S ⊆ S := by
  rintro p ⟨ht,δ,hδ,h⟩
  exact h p ht (by simp [hδ.le])

theorem core_back (hp : p ∈ core ν S) (hq : 0 ≤ time n q)
    (h : dist p q ≤ ν * (time n p - time n q)) : q ∈ core ν S := by
  obtain ⟨_,δ,hδ,hp'⟩ := hp
  refine ⟨hq,δ,hδ,fun z hz hqz => hp' z hz ?_⟩
  exact (dist_triangle p q z).trans (by linarith only [h,hqz])

theorem core_open (S : Set (Space n)) : IsOpen (downstairs (core ν S)) := by
  rw [isOpen_iff_mem_nhds]
  rintro p (hp|⟨_,δ,hδ,h⟩)
  · exact mem_of_superset ((isOpen_lt (time n).continuous continuous_const).mem_nhds hp)
      (fun _ hq => Or.inl hq)
  have near : ∀ᶠ q in 𝓝 p, dist p q + ν * (time n q - time n p) < δ/2 := by
    have c : Continuous (fun q => dist p q + ν * (time n q - time n p)) :=
      (continuous_const.dist continuous_id).add
        (continuous_const.mul ((time n).continuous.sub continuous_const))
    exact (c.tendsto p).eventually (gt_mem_nhds (by simp [hδ]))
  filter_upwards [near] with q hq
  rcases lt_or_ge (time n q) 0 with ht|ht
  · exact Or.inl ht
  refine Or.inr ⟨ht,δ/2,half_pos hδ,fun z hz hqz => h z hz ?_⟩
  exact (dist_triangle p q z).trans (by linarith only [hq,hqz])

theorem core_vertical (hn : 1 ≤ ν) (hp : p ∈ core ν S) :
    MapsTo (vertical p) (Icc 0 (time n p)) (core ν S) := by
  intro t ht
  apply core_back hp (by rw [time_vertical]; exact ht.1)
  rw [time_vertical]
  have nn := sub_nonneg.mpr ht.2
  apply le_trans _ (le_mul_of_one_le_left nn hn)
  apply (dist_pi_le_iff nn).mpr
  intro j
  cases j with
  | none =>
    change dist (time n p) (time n (vertical p t)) ≤ _
    rw [time_vertical,Real.dist_eq,abs_of_nonneg nn]
  | some i =>
    have he : vertical p t (some i) = p (some i) := by
      cases i using Fin.cases with
      | zero => exact long_event _ _ _
      | succ k => exact congrFun (transverse_event _ _ _) k
    rwa [he,dist_self]

theorem core_shift {w : Space n} (hw : time n w = 0)
    (hs : ∀ p, p + w ∈ S ↔ p ∈ S) (p : Space n) :
    p+w ∈ core ν S ↔ p ∈ core ν S := by
  have add (z : Space n) : time n (z+w) = time n z := by simp [hw]
  constructor
  · rintro ⟨ht,δ,hδ,h⟩
    refine ⟨(add p) ▸ ht,δ,hδ,fun z hz hqz => (hs z).mp (h (z+w) ?_ ?_)⟩
    · rwa [add]
    · rwa [add,add,dist_add_right]
  · rintro ⟨ht,δ,hδ,h⟩
    refine ⟨by rwa [add],δ,hδ,?_⟩
    intro z hz hqz
    have t : time n (z-w) = time n z := by simp [hw]
    have he : dist p (z-w) = dist (p+w) z := by
      rw [← dist_add_right p (z-w) w,sub_add_cancel]
    have h' := h (z-w) (by rwa [t]) (by rwa [he,t,← add p])
    simpa only [sub_add_cancel] using (hs (z-w)).mpr h'

theorem core_complete (hn : 1 ≤ ν) (S : Set (Space n)) (u : Space n → E) :
    CompletePast (fixedCone P K ν).B u (core ν S) := by
  intro γ a b ha hab hγ hmem
  have bound : ∀ t ∈ Ioc a b, ∀ w ∈ (fixedCone P K ν).B (u (γ t)), ‖w‖ ≤ ν :=
    fun _ _ _ hw => hw
  obtain ⟨q,hq,ht,distb⟩ := bounded_arc_limit hγ hab (zero_lt_one.trans_le hn) bound
  refine ⟨q,core_back (hmem (right_mem_Ioc.mpr hab)) (by rwa [ht]) ?_,hq⟩
  rwa [ht,hγ.time_eq b (right_mem_Ioc.mpr hab)]

/-- Every point below the old graph belongs to the core. -/
theorem below_core {T : Y n → ℝ} {L : ℝ} (hn : 1 ≤ ν)
    (small : L*ν < 1)
    (slope : ∀ p q, T (transverse p)-T (transverse q) ≤ L*dist p q)
    (sub : below T ⊆ S) : below T ⊆ core ν S := by
  intro p hp
  have gap := sub_pos.mpr hp.2
  have hn' := zero_lt_one.trans_le hn
  refine ⟨hp.1,_,half_pos (mul_pos hn' gap),?_⟩
  intro q hq hd
  apply sub
  refine ⟨hq,?_⟩
  by_contra! bad
  have h1 := (sub_le_sub_left bad (T (transverse p))).trans (slope p q)
  linarith only [hd,mul_pos hn' gap,mul_le_mul_of_nonneg_left h1 hn'.le,
    mul_le_mul_of_nonneg_right small.le (dist_nonneg (x := p) (y := q))]

/-- Near a point of the old roof, any part of a slightly enlarged past
cone that lies above the old graph is confined to the restart patch. -/
theorem roof_core {T : Y n → ℝ} {L : ℝ} (hn : 1 ≤ ν) (small : L*ν < 1)
    (slope : ∀ p q, T (transverse p)-T (transverse q) ≤ L*dist p q)
    (sub : below T ⊆ S) (ht : 0 ≤ time n p) (hp : p ∈ roof T)
    (patch : S ∈ 𝓝 p) : p ∈ core ν S := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp patch
  have pos := sub_pos.mpr small
  refine ⟨ht,(1-L*ν)*(r/2),mul_pos pos (half_pos hr),?_⟩
  intro q hq hd
  by_cases inside : time n q < T (transverse q)
  · exact sub ⟨hq,inside⟩
  have st : time n p - time n q ≤ L*dist p q := by
    rw [show time n p = T (transverse p) from hp]
    exact (sub_le_sub_left (not_lt.mp inside) _).trans (slope p q)
  apply hb
  rw [Metric.mem_ball,dist_comm]
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith only [hd,mul_le_mul_of_nonneg_left st (zero_le_one.trans hn),mul_pos pos hr]


/-- A local extension across a regular point, expressed on a periodic
lift. There is no prescribed lifetime away from this open patch.
Neither a causal boundary nor a new time subgraph is part of this input. -/
structure Patch (d : Development P) (p : Space n) where
  O : Set (Space n)
  openSet : IsOpen O
  here : p ∈ O
  v : Space n → E
  periodic : ∀ i : Fin n, ∀ q, q + P.period i • e (some i.succ) ∈ O ↔ q ∈ O
  shift : ∀ i : Fin n, ∀ q ∈ O, v (q + P.period i • e (some i.succ)) = v q
  safe : MapsTo v O P.Ω
  smooth : ∀ q ∈ O, ContDiffAt ℝ 1 v q
  solves : ∀ q ∈ O, equation P.A P.D v q
  agrees : EqOn v d.sol (O ∩ d.dom)

set_option maxHeartbeats 900000 in
theorem patch_extension (hn : 1 ≤ ν) {L : ℝ} (small : L*ν < 1)
    {T : Y n → ℝ} (slope : ∀ p q, T (transverse p)-T (transverse q) ≤ L*dist p q)
    (d : Development (fixedCone P K ν)) (hd : d.dom = below T)
    (ht : 0 ≤ time n p) (hp : p ∈ roof T) (w : Patch d p) :
    ∃ f : Development (fixedCone P K ν), p ∈ f.dom ∧ d.dom ⊆ f.dom ∧
      EqOn f.sol d.sol d.dom := by
  classical
  let U := d.dom ∪ w.O
  let u := fun q => if q ∈ d.dom then d.sol q else w.v q
  have old : EqOn u d.sol d.dom := fun _ h => if_pos h
  have new : EqOn u w.v w.O := by
    intro q hq
    by_cases h : q ∈ d.dom
    · exact (old h).trans (w.agrees ⟨hq,h⟩).symm
    exact if_neg h
  have sub : below T ⊆ U := hd ▸ subset_union_left
  have inc : d.dom ⊆ core ν U := hd.symm ▸ below_core hn small slope sub
  have add : p ∈ core ν U := roof_core hn small slope sub ht hp
    (mem_of_superset (w.openSet.mem_nhds w.here) subset_union_right)
  have per (i : Fin n) (q) : q + P.period i • e (some i.succ) ∈ U ↔ q ∈ U :=
    or_congr (d.periodic i q) (w.periodic i q)
  let f : Development (fixedCone P K ν) := {
    dom := core ν U
    sol := u
    nonneg := fun _ h => h.1
    relative := core_open U
    initial := fun q h => inc (d.initial q h)
    segment := fun _ h => core_vertical hn h
    periodic := fun i q => core_shift (by simp [fixedCone,Cartesian.time,Cartesian.e]) (per i) q
    shift := by
      intro i q hq
      rcases core_sub hq with h|h
      · exact (old ((d.periodic i q).mpr h)).trans ((d.shift i q h).trans (old h).symm)
      exact (new ((w.periodic i q).mpr h)).trans ((w.shift i q h).trans (new h).symm)
    safe := by
      intro q hq
      rcases core_sub hq with h|h
      · rw [old h]
        exact d.safe h
      rw [new h]
      exact w.safe h
    trace := fun q h => (old (d.initial q h)).trans (d.trace q h)
    smooth := by
      intro q hq
      rcases core_sub hq with h|h
      · exact (d.smooth q h).congr_of_eventuallyEq
          (eventually_of_mem (d.near h) fun _ hr => old hr) (old h)
      exact ((w.smooth q h).congr_of_eventuallyEq
        (eventually_of_mem (w.openSet.mem_nhds h) fun _ hr => new hr)).contDiffWithinAt
    solves := by
      intro q hq hqt
      rcases core_sub hq with h|h
      · have eq : u =ᶠ[𝓝 q] d.sol :=
          eventually_of_mem (d.nhds_of_pos h hqt) fun _ hr => old hr
        rw [equation,eq.fderiv_eq,eq.eq_of_nhds]
        exact d.solves q h hqt
      have eq : u =ᶠ[𝓝 q] w.v := eventually_of_mem (w.openSet.mem_nhds h) fun _ hr => new hr
      rw [equation,eq.fderiv_eq,eq.eq_of_nhds]
      exact w.solves q h
    complete := core_complete (P := P) (K := K) hn U u }
  exact ⟨f,add,inc,old⟩

/-- This local form uses no assumption about the existence of larger
developments. A classical extension on each regular patch suffices. -/
theorem fixed_local_boundary (sys : Branch.Symmetric Q.A Q.D M Q.Ω) (cp : IsCompact W)
    (safe : W ⊆ Q.Ω) (hn : 1 ≤ ν) (speed : SpeedBound Q M W ν)
    (d : Development (fixedCone Q W ν)) {T : Y n → ℝ} (pos : ∀ y, 0 < T y)
    (hd : d.dom = below T) {L : ℝ} (small : L*ν < 1)
    (slope : ∀ p q, T (transverse p)-T (transverse q) ≤ L*dist p q)
    (g : Chart d.sol T)
    (regular : ∀ x y, x ≠ g.location y → Nonempty (Patch d (event (T y) x y))) :
    ∃ f : Development (fixedCone Q W ν), Greatest f ∧ f.dom = unionDom (fixedCone Q W ν) ∧
      frontier f.dom ∩ roof T = range g.contact := by
  apply fixed_boundary sys cp safe hn speed d pos hd g
  intro x y hx
  obtain ⟨w⟩ := regular x y hx
  obtain ⟨f,hf,_⟩ := patch_extension hn small slope d hd
    (by simpa only [time_event] using (pos y).le) (by simp [roof]) w
  exact ⟨f,hf⟩


/-!
## A fixed-cone development directly from the physical incoming field

The speed can be fixed before the incoming data or the roof are known.
The top-slope bound is imposed only on the incoming field. It is not a
condition on the entire comparison class.
-/

theorem transverse_dist (p q : Space n) : dist (transverse p) (transverse q) ≤ dist p q :=
  (dist_pi_le_iff dist_nonneg).mpr fun i =>
    (dist_pi_le_iff dist_nonneg).mp le_rfl (some i.succ)

theorem lift_slope {T : Y n → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (slope : ∀ y z, T y - T z ≤ L*dist y z) (p q : Space n) :
    T (transverse p)-T (transverse q) ≤ L*dist p q :=
  (slope _ _).trans (mul_le_mul_of_nonneg_left (transverse_dist p q) hL)

theorem transverse_shift (p : Space n) (i : Fin n) (s : ℝ) :
    transverse (p + s • e (some i.succ)) =
      transverse p + s • (Pi.single i 1 : Y n) := by
  ext j
  simp [transverse,Cartesian.e,Pi.single_apply]

theorem below_relative {T : Y n → ℝ} (pos : ∀ y, 0 < T y) (ct : Continuous T) :
    IsOpen (downstairs (below T)) := by
  have he : downstairs (below T) = {p | time n p < T (transverse p)} := by
    ext p
    constructor
    · rintro (ht|ht)
      · exact lt_trans ht (pos _)
      exact ht.2
    · intro h
      exact (lt_or_ge (time n p) 0).imp_right fun h' => ⟨h',h⟩
  rw [he]
  exact isOpen_lt (time n).continuous (ct.comp continuous_transverse)

omit [FiniteDimensional ℝ V] in
def incoming (Q : Problem n V) (W : Set V) {ν : ℝ} (hn : 1 ≤ ν)
    {T : Y n → ℝ} {u : Space n → V}
    (classicalSol : Overlap.Classical Q.A Q.D W T u)
    (base : ∀ p, time n p = 0 → u p = Q.g p)
    (topPeriod : ∀ i : Fin n, Function.Periodic T (Q.period i • (Pi.single i 1 : Y n)))
    (fieldPeriod : ∀ i : Fin n, ∀ p ∈ below T, u (p + Q.period i • e (some i.succ)) = u p)
    (pos : ∀ y, 0 < T y) {L : ℝ} (hL : 0 ≤ L) (small : L*ν < 1)
    (slope : ∀ y z, T y - T z ≤ L*dist y z) :
    Development (fixedCone Q W ν) where
  dom := below T
  sol := u
  nonneg := fun _ hp => hp.1
  relative := below_relative pos classicalSol.top
  initial := fun p ht => ⟨ht.ge,ht.symm ▸ pos (transverse p)⟩
  segment := by
    intro p hp s hs
    change 0 ≤ time n (vertical p s) ∧ time n (vertical p s) < T (transverse (vertical p s))
    rw [time_vertical,vertical,transverse_event]
    exact ⟨hs.1,hs.2.trans_lt hp.2⟩
  periodic := by
    intro i p
    have eq : time n (p + Q.period i • e (some i.succ)) = time n p := by
      simp [Cartesian.time,Cartesian.e]
    simp only [fixedCone,below,mem_setOf_eq,eq,transverse_shift,topPeriod i (transverse p)]
  shift := fieldPeriod
  safe := classicalSol.safe
  trace := base
  smooth := by
    intro p hp
    have near : below T ∈ 𝓝[world n] p := by
      rw [← Filter.eventually_mem_set,eventually_nhdsWithin_iff]
      filter_upwards [(below_relative pos classicalSol.top).mem_nhds (Or.inr hp)] with q hq hnn
      exact omit_neg hnn hq
    exact (classicalSol.smooth p hp).mono_of_mem_nhdsWithin near
  solves := classicalSol.pde
  complete := complete_incoming (zero_lt_one.trans_le hn) hL small
    (lift_slope hL slope) (fun _ _ _ hw => hw)

theorem incoming_boundary (sys : Branch.Symmetric Q.A Q.D M Q.Ω) (cp : IsCompact W)
    (safe : W ⊆ Q.Ω) (hn : 1 ≤ ν) (speed : SpeedBound Q M W ν)
    {T : Y n → ℝ} {u : Space n → V}
    (classicalSol : Overlap.Classical Q.A Q.D W T u)
    (base : ∀ p, time n p = 0 → u p = Q.g p)
    (topPeriod : ∀ i : Fin n, Function.Periodic T (Q.period i • (Pi.single i 1 : Y n)))
    (fieldPeriod : ∀ i : Fin n, ∀ p ∈ below T, u (p + Q.period i • e (some i.succ)) = u p)
    (pos : ∀ y, 0 < T y) {L : ℝ} (hL : 0 ≤ L) (small : L*ν < 1)
    (slope : ∀ y z, T y - T z ≤ L*dist y z) (g : Chart u T) :
    ∃ f : Development (fixedCone Q W ν), Greatest f ∧ f.dom = unionDom (fixedCone Q W ν) ∧
      below T ⊆ f.dom ∧ EqOn f.sol u (below T) ∧ range g.contact ⊆ frontier f.dom := by
  let d := incoming Q W hn classicalSol base topPeriod fieldPeriod pos hL small slope
  let h := fixed_overlap sys cp safe hn speed
  let f := greatest h d
  have hf : Greatest f := greatest_property h d
  refine ⟨f,hf,rfl,(hf d).1,(hf d).2,?_⟩
  rintro _ ⟨y,rfl⟩
  exact contact_frontier d f hf pos rfl g y

/-- The order of the quantifiers allows a single cone for every
sufficiently small slope and every such solution valued in W. No
continuation at regular points is needed for the frontier inclusion. -/
theorem fixed_incoming (Q : Problem n V) (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (cp : IsCompact W) (safe : W ⊆ Q.Ω) :
    ∃ ν : ℝ, 1 ≤ ν ∧ SpeedBound Q M W ν ∧
      (∀ v ∈ W, propagation Q M v ⊆ (fixedCone Q W ν).B v) ∧
      ∀ (T : Y n → ℝ) (u : Space n → V) (L : ℝ),
        Overlap.Classical Q.A Q.D W T u →
        (∀ p, time n p = 0 → u p = Q.g p) →
        (∀ i : Fin n, Function.Periodic T (Q.period i • (Pi.single i 1 : Y n))) →
        (∀ i : Fin n, ∀ p ∈ below T, u (p + Q.period i • e (some i.succ)) = u p) →
        (∀ y, 0 < T y) → 0 ≤ L → L*ν < 1 → (∀ y z, T y - T z ≤ L*dist y z) →
        ∀ g : Chart u T, ∃ f : Development (fixedCone Q W ν), Greatest f ∧
          f.dom = unionDom (fixedCone Q W ν) ∧ below T ⊆ f.dom ∧
          EqOn f.sol u (below T) ∧ range g.contact ⊆ frontier f.dom := by
  obtain ⟨ν,hn,speed⟩ := fixed_speed sys cp safe
  exact ⟨ν,hn,speed,contains_propagation sys safe hn speed,
    fun _ _ _ sol base top per pos hL small slope g =>
      incoming_boundary sys cp safe hn speed sol base top per pos hL small slope g⟩

end FixedCone
end
end Cusp.FullBoundary

#print axioms Cusp.FullBoundary.complete_below_graph
#print axioms Cusp.FullBoundary.overlap_past
#print axioms Cusp.FullBoundary.greatest_property
#print axioms Cusp.FullBoundary.boundary_of_greatest
#print axioms Cusp.FullBoundary.compare_tube
#print axioms Cusp.FullBoundary.physical_overlap
#print axioms Cusp.FullBoundary.physical_boundary
#print axioms Cusp.FullBoundary.fixed_greatest
#print axioms Cusp.FullBoundary.fixed_boundary
#print axioms Cusp.FullBoundary.fixed_local_boundary
#print axioms Cusp.FullBoundary.fixed_incoming


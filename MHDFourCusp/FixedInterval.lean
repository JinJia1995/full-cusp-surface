import MHDFourCusp.AmplitudeStep
import MHDFourCusp.ParameterSlab

/-!
# A smooth family on every fixed time interval

Each step uses the same existence radius. We are free to restrict the
parameter on earlier slices because the new parametrization is the
identity near zero. Two-sided uniqueness identifies the fields near
the entire joining slice. A finite iteration therefore preserves joint
smoothness in amplitude, time and position.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.FixedTime
open PlaneBlock PlaneEquations Set Filter
open scoped ContDiff Topology
noncomputable section

variable {G : Set State} {r s t : ℝ} {U V : FamilyField}

def shift (s : ℝ) (z : Point) : Point := z + (s,0)

theorem shift_smooth (s : ℝ) : ContDiff ℝ ∞ (shift s) :=
  contDiff_id.add contDiff_const

theorem translated {F : Field} (s : ℝ) (z : Point) (h : SolutionAt 1 F (shift s z)) :
    SolutionAt 1 (F ∘ shift s) z := by
  have sm := (shift_smooth s).continuous.continuousAt (x := z)
  refine ⟨h.smooth.comp z ((shift_smooth s).of_le (by decide)).contDiffAt,
    h.admissible,sm.eventually h.plane,?_⟩
  filter_upwards [sm.eventually h.near] with x hx
  have he : fderiv ℝ (F ∘ shift s) x = fderiv ℝ F (shift s x) := by
    rw [fderiv_comp x hx.diff ((shift_smooth s).differentiable (by simp) x)]
    have hd : HasFDerivAt (shift s) (ContinuousLinearMap.id ℝ Point) x :=
      (hasFDerivAt_id _).add_const _
    rw [hd.fderiv]
    rfl
  rw [he]
  exact hx.system.self_of_nhds

theorem transfer {F H : Field} {z : Point} (h : SolutionAt 1 F z)
    (he : H =ᶠ[𝓝 z] F) : SolutionAt 1 H z := by
  refine ⟨h.smooth.congr_of_eventuallyEq he,he.self_of_nhds.symm ▸ h.admissible,?_,?_⟩
  · filter_upwards [he,h.plane] with x hx hp
    rw [hx]; exact hp
  · filter_upwards [he.eventuallyEq_nhds,h.system] with x hx hp
    rw [hx.fderiv_eq,hx.self_of_nhds]
    exact hp

theorem fixed_smooth (h : ContDiff ℝ ∞ (Function.uncurry U)) (ε : ℝ) : ContDiff ℝ ∞ (U ε) :=
  h.comp (contDiff_const.prodMk contDiff_id)

/-- Any time slice of an earlier step supplies a new seed. -/
theorem Local.slice {F : Data} {m : ℝ → ℝ} (h : Local V G r) (hg : Range G)
    (hF : Seed F) (hm : m =ᶠ[𝓝 0] id) (hi : ∀ e x, V e (0,x) = F (m e,x))
    (ht : |t| < r) : Seed (fun p => V p.1 (t,p.2)) := by
  have vel (e i z) (hz : |z.1| < r) := hg.slow i _ (h.values e z hz)
  refine ⟨h.smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)),?_,?_,?_⟩
  · exact fun e x => (h.solution e (t,x) ht).plane.self_of_nhds
  · intro x
    apply PlaneRays.slab_rest (h.solution 0) (fixed_smooth h.smooth 0) (vel 0) ht
    intro y _
    rw [hi,hm.self_of_nhds]
    exact hF.zero y
  · obtain ⟨D,hD⟩ := hF.tail
    refine ⟨D + 2*|t|,?_⟩
    intro e x hx
    exact PlaneRays.slab_tail (h.solution e) (fixed_smooth h.smooth e) (vel e)
      (fun y hy => (hi e y).trans (hD _ _ hy)) ht hx

structure Segment (U : FamilyField) (G : Set State) (r t : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry U)
  initial : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ x, U ε (0,x) = data ε x
  live : ∀ ε z, z.1 ∈ Ioo (-r) t → U ε z ∈ G ∧ SolutionAt 1 (U ε) z
  slice : ∀ s ∈ Ioo (-r) t, Seed (fun p => U p.1 (s,p.2))

theorem begin_segment (hg : Range G) (solver : Solve G r) : ∃ U, Segment U G r r := by
  obtain ⟨V,m,hv,_,he,hf⟩ := solver _ seed
  refine ⟨V,hv.smooth,?_,fun ε z hz =>
    ⟨hv.values ε z (abs_lt.mpr hz),hv.solution ε z (abs_lt.mpr hz)⟩,
    fun _ ht => hv.slice hg seed he hf (abs_lt.mpr ht)⟩
  filter_upwards [he] with e he'
  intro x
  rw [hf,he']
  rfl

/-- Reparametrize the earlier solution only in the auxiliary variable. -/
theorem Segment.reparam (u : Segment U G r t) {m : ℝ → ℝ}
    (hm : ContDiff ℝ ∞ m) (he : m =ᶠ[𝓝 0] id) : Segment (U ∘ m) G r t := by
  refine ⟨u.smooth.comp ((hm.comp contDiff_fst).prodMk contDiff_snd),?_,
    fun e => u.live (m e),?_⟩
  · filter_upwards [he,u.initial] with e he' hi
    simp only [Function.comp_apply,he',id_eq]
    exact hi
  · intro s hs
    have h := u.slice s hs
    obtain ⟨D,hD⟩ := h.tail
    refine ⟨h.smooth.comp ((hm.comp contDiff_fst).prodMk contDiff_snd),
      fun e => h.plane (m e),?_,D,fun e => hD (m e)⟩
    intro x
    simp only [Function.comp_apply,he.self_of_nhds,id_eq]
    exact h.zero x

def join (U V : FamilyField) (s ε : ℝ) (z : Point) :=
  if z.1 ≤ s then U ε z else V ε (shift (-s) z)

theorem overlap (u : Segment U G r (s+r/2)) (v : Local V G r)
    (hg : Range G) (hs : 0 ≤ s)
    (trace : ∀ ε x, V ε (0,x) = U ε (s,x)) (ε : ℝ)
    (z : Point) (hz : |z.1-s| < r/2) : U ε z = V ε (shift (-s) z) := by
  have g (p : Point) (hp : |p.1| < r/2) := u.live ε (shift s p) (by
    simp only [shift,Prod.fst_add,mem_Ioo]
    constructor <;> linarith [(abs_lt.mp hp).1,(abs_lt.mp hp).2])
  have lt (p : Point) (hp : |p.1| < r/2) : |p.1| < r := by linarith [abs_nonneg p.1]
  have h := PlaneRays.slab_agree (U := U ε ∘ shift s) (V := V ε)
    (fun p hp => translated s p (g p hp).2)
    (fun p hp => v.solution ε p (lt p hp))
    ((fixed_smooth u.smooth ε).comp (shift_smooth _)) (fixed_smooth v.smooth ε)
    (fun i p hp => hg.slow i _ (g p hp).1)
    (fun i p hp => hg.slow i _ (v.values ε p (lt p hp)))
    (x := z.2) hz (fun y _ => by simp [shift,trace])
  rcases z with ⟨p,q⟩
  simpa [shift,sub_eq_add_neg] using h

theorem paste (u : Segment U G r (s+r/2)) (v : Local V G r)
    (hg : Range G) (hr : 0 < r) (hs : 0 ≤ s)
    (trace : ∀ ε x, V ε (0,x) = U ε (s,x))
    (seedV : ∀ t, |t| < r → Seed (fun p => V p.1 (t,p.2))) :
    Segment (join U V s) G r (s+r) := by
  have left (ε : ℝ) (z : Point) (hz : z.1 < s+r/2) : join U V s ε z = U ε z := by
    unfold join
    split
    · rfl
    · rename_i h
      exact (overlap u v hg hs trace ε z (by rw [abs_lt]; constructor <;> linarith)).symm
  have right (ε : ℝ) (z : Point) (hz : s < z.1) :
      join U V s ε z = V ε (shift (-s) z) := if_neg hz.not_le
  refine ⟨?_,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.2.1 < s+r/2
    · apply u.smooth.contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_snd.fst.continuousAt.preimage_mem_nhds
        (gt_mem_nhds hz)] with p hp
      exact left p.1 p.2 hp
    · have hl : s < z.2.1 := by linarith
      have hc : ContDiff ℝ ∞ (fun p : ℝ × Point => V p.1 (shift (-s) p.2)) :=
        v.smooth.comp (contDiff_fst.prodMk ((shift_smooth _).comp contDiff_snd))
      apply hc.contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_snd.fst.continuousAt.preimage_mem_nhds
        (lt_mem_nhds hl)] with p hp
      exact right p.1 p.2 hp
  · filter_upwards [u.initial] with ε hε
    intro x
    exact (left ε (0,x) (by change 0 < _; linarith)).trans (hε x)
  · intro ε z hz
    rcases le_or_gt z.1 s with h|h
    · have he : z.1 < s+r/2 := by linarith
      have hp := u.live ε z ⟨hz.1,he⟩
      refine ⟨(left ε z he).symm ▸ hp.1,transfer hp.2 ?_⟩
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (gt_mem_nhds he)] with p h'
      exact left ε p h'
    · have hm : |(shift (-s) z).1| < r := by
        simp only [shift,Prod.fst_add,abs_lt]
        constructor <;> linarith [hz.2]
      refine ⟨(right ε z h).symm ▸ v.values ε _ hm,transfer (translated (-s) z
        (v.solution ε _ hm)) ?_⟩
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (lt_mem_nhds h)] with p h'
      exact right ε p h'
  · intro t ht
    rcases le_or_gt t s with h|h
    · simp only [join,if_pos h]
      exact u.slice t ⟨ht.1,by linarith⟩
    · simp only [join,if_neg h.not_le,shift,Prod.mk_add_mk,add_zero]
      exact seedV (t + -s) (by rw [abs_lt];constructor <;> linarith [ht.2])

theorem advance (u : Segment U G r t) (hg : Range G) (hr : 0 < r)
    (solver : Solve G r) (ht : r ≤ t) : ∃ V, Segment V G r (t+r/2) := by
  let s := t-r/2
  have hs : 0 ≤ s := by dsimp [s];linarith
  have hF := u.slice s (by constructor <;> dsimp [s] <;> linarith)
  obtain ⟨V,m,hv,hm,he,hf⟩ := solver _ hF
  have u' := u.reparam hm he
  have u'' : Segment (U ∘ m) G r (s+r/2) := by
    rw [show s+r/2 = t by dsimp [s]; ring]
    exact u'
  rw [show t+r/2 = s+r by dsimp [s]; ring]
  exact ⟨_,paste u'' hv hg hr hs hf (fun _ h => hv.slice hg hF he hf h)⟩

theorem iterate (hg : Range G) (hr : 0 < r) (solver : Solve G r) (n : ℕ) :
    ∃ U, Segment U G r (r+n*(r/2)) := by
  induction n with
  | zero => simpa using begin_segment hg solver
  | succ n ih =>
    obtain ⟨U,u⟩ := ih
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact advance u hg hr solver (le_add_of_nonneg_right (by positivity))

open Linearized.Scaled

/-- The length T is fixed before selecting the amplitude neighborhood.
No solution or differentiability in the parameter is an input. -/
theorem family (ho : IsOpen G) (hr : rest ∈ G) (hg : Range G) {T : ℝ} (hT : 0 < T) :
    ∃ U : FamilyField, ContDiff ℝ ∞ (Function.uncurry U) ∧
      (∀ᶠ ε in 𝓝 (0:ℝ), ∀ x, U ε (0,x) = data ε x) ∧
      (∀ ε z, z.1 ∈ Ico 0 T → U ε z ∈ G ∧ SolutionAt 1 (U ε) z) ∧
      (∀ i, Slab (quotient U) (rayChart U i) i T) := by
  obtain ⟨r,hpos,hsolver⟩ := uniform ho hr hg.safe
  obtain ⟨n,hn⟩ := exists_nat_gt (T/(r/2))
  have ht := (div_lt_iff₀ (half_pos hpos)).mp hn
  obtain ⟨U,u⟩ := iterate hg hpos hsolver n
  have reach (t : ℝ) (hx : t ∈ Ico 0 T) : t ∈ Ioo (-r) (r+n*(r/2)) :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨U,u.smooth,u.initial,fun e z hz => u.live e z (reach _ hz),?_⟩
  intro i
  refine Slab.of_family hT u.smooth (fun z hz => (u.slice _ (reach _ hz)).zero z.2)
    u.initial (Eventually.of_forall fun e z hz => ?_) (Eventually.of_forall fun e z hz =>
      (u.live e z (reach _ (Ioo_subset_Ico_self hz))).2)
  have h := (u.live e z (reach _ hz)).1
  exact ⟨hg.safe h,hg.slow i _ h⟩

theorem slabs {T : ℝ} (hT : 0 < T) :
    ∃ U : FamilyField, ∀ i, Slab (quotient U) (rayChart U i) i T := by
  obtain ⟨r,hr,ho,hv,_⟩ := PlaneRays.rest_neighborhood
  obtain ⟨U,_,_,_,h⟩ := family Metric.isOpen_ball (Metric.mem_ball_self hr)
    ⟨Metric.ball_subset_closedBall.trans ho,
      fun i u hu => hv i u (Metric.ball_subset_closedBall hu)⟩ hT
  exact ⟨U,h⟩

end
end MHDFourCusp.MHD.FixedTime

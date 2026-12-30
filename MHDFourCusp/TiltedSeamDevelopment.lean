import MHDFourCusp.TiltedSeamCausal
import MHDFourCusp.TiltedSeamPaste

/-! A local graph restart can be attached to the original Cauchy datum
without first comparing two solutions on their whole open overlap. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.TiltedSeam
open Cusp Cusp.FullBoundary Cartesian Set Filter
open scoped Topology ContDiff

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Problem n E} (u : Development P)
variable {R T : Space n → ℝ} {V : Space n → E}

/-- Data of a local restart. The old trace need not be defined below
the fabricated exterior portion of the computational graph. -/
structure Restart : Prop where
  Rcont : Continuous R
  Tcont : Continuous T
  positive : ∀ p, 0 < R p
  Rvertical : ∀ p t, R (vertical p t) = R p
  Tvertical : ∀ p t, T (vertical p t) = T p
  Rper : ∀ i p, R (p+P.period i • e (some i.succ)) = R p
  Tper : ∀ i p, T (p+P.period i • e (some i.succ)) = T p
  traceInside : ∀ p, time n p = R p → time n p < T p → p ∈ u.dom
  trace : ∀ p, time n p = R p → time n p < T p →
    u.sol p = V p ∧ fderiv ℝ u.sol p = fderiv ℝ V p
  smooth : ContDiff ℝ 1 V
  safe : ∀ p, R p ≤ time n p → time n p < T p → V p ∈ P.Ω
  solves : ∀ p, R p ≤ time n p → time n p < T p → equation P.A P.D V p
  periodic : ∀ i p, R p ≤ time n p → time n p < T p →
    V (p+P.period i • e (some i.succ)) = V p

variable (h : Restart (R := R) (T := T) (V := V) u)
include h

theorem among_old (p : Space n) (hp : time n p < R p) :
    pasted R u.sol V =ᶠ[𝓝 p] u.sol := by
  filter_upwards [(isOpen_lt (time n).continuous h.Rcont).mem_nhds hp] with q hq
  exact if_pos hq

theorem among_new (p : Space n) (hp : R p < time n p) :
    pasted R u.sol V =ᶠ[𝓝 p] V := by
  filter_upwards [(isOpen_lt h.Rcont (time n).continuous).mem_nhds hp] with q hq
  exact if_neg (not_lt_of_ge hq.le)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] h in
theorem vertical_vertical (p : Space n) (s t : ℝ) :
    vertical (vertical p s) t = vertical p t := by
  simp [vertical,FullAtlas.long_event,FullAtlas.transverse_event]

theorem build (causal : CompletePast P.B (pasted R u.sol V) (clipped u.dom R T)) :
    ∃ d : Development P, d.dom = clipped u.dom R T ∧ d.sol = pasted R u.sol V := by
  let F := pasted R u.sol V
  let D := clipped u.dom R T
  have nonneg : D ⊆ world n := by
    intro p hp
    rcases hp with old | new
    · exact u.nonneg old.1
    · exact (h.positive p).le.trans new.1
  have rel : IsOpen (downstairs D) := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    rcases hp with ht | hp
    · exact Filter.mem_of_superset ((isOpen_lt (time n).continuous continuous_const).mem_nhds ht)
        (fun _ hq => Or.inl hq)
    rcases hp with old | new
    · filter_upwards [u.relative.mem_nhds (Or.inr old.1),
        (isOpen_lt (time n).continuous h.Rcont).mem_nhds old.2] with q hq hl
      exact hq.elim Or.inl (fun ho => Or.inr (Or.inl ⟨ho,hl⟩))
    · rcases new.1.eq_or_lt with e₁ | lt
      · have pO := h.traceInside p e₁.symm new.2
        have ht := (h.positive p).trans_le new.1
        filter_upwards [u.nhds_of_pos pO ht,
          (isOpen_lt (time n).continuous h.Tcont).mem_nhds new.2] with q hq hh
        by_cases k : time n q < R q
        · exact Or.inr (Or.inl ⟨hq,k⟩)
        · exact Or.inr (Or.inr ⟨not_lt.mp k,hh⟩)
      · filter_upwards [(isOpen_lt h.Rcont (time n).continuous).mem_nhds lt,
          (isOpen_lt (time n).continuous h.Tcont).mem_nhds new.2] with q hq hh
        exact Or.inr (Or.inr ⟨hq.le,hh⟩)
  have initial (p : Space n) (hp : time n p = 0) : p ∈ D :=
    Or.inl ⟨u.initial p hp,by rw [hp]; exact h.positive p⟩
  have seg (p : Space n) (hp : p ∈ D) (s : ℝ) (hs : s ∈ Icc 0 (time n p)) :
      vertical p s ∈ D := by
    rcases hp with old | new
    · exact Or.inl ⟨u.segment p old.1 hs,by
        rw [time_vertical,h.Rvertical]; exact hs.2.trans_lt old.2⟩
    · by_cases hlt : s < R p
      · let q := vertical p (R p)
        have qR : time n q = R q := by simp [q,h.Rvertical]
        have qT : time n q < T q := by
          simpa only [q,time_vertical,h.Tvertical] using new.1.trans_lt new.2
        have qO := h.traceInside _ qR qT
        have he : vertical p s = vertical q s := (vertical_vertical p (R p) s).symm
        refine Or.inl ⟨?_,by rwa [time_vertical,h.Rvertical]⟩
        rw [he]
        apply u.segment _ qO
        exact ⟨hs.1,by simpa only [q,time_vertical] using hlt.le⟩
      · exact Or.inr (by
          rw [time_vertical,h.Rvertical,h.Tvertical]
          exact ⟨not_lt.mp hlt,hs.2.trans_lt new.2⟩)
  have periodic (i : Fin n) (p : Space n) :
      p + P.period i • e (some i.succ) ∈ D ↔ p ∈ D := by
    have ht : time n (p + P.period i • e (some i.succ)) = time n p := by simp [time,e]
    simp only [D,clipped,mem_setOf_eq,ht,h.Rper,h.Tper,u.periodic]
  have shift (i : Fin n) (p : Space n) (hp : p ∈ D) :
      F (p + P.period i • e (some i.succ)) = F p := by
    have ht : time n (p + P.period i • e (some i.succ)) = time n p := by simp [time,e]
    rcases hp with old | new
    · simpa only [F,pasted,ht,h.Rper,if_pos old.2] using u.shift i p old.1
    · simpa only [F,pasted,ht,h.Rper,if_neg (not_lt_of_ge new.1)] using h.periodic i p new.1 new.2
  have safe : MapsTo F D P.Ω := by
    intro p hp
    rcases hp with old | new
    · simpa only [F,pasted,if_pos old.2] using u.safe old.1
    · simpa only [F,pasted,if_neg (not_lt_of_ge new.1)] using h.safe p new.1 new.2
  have smooth (p : Space n) (hp : p ∈ D) : ContDiffWithinAt ℝ 1 F (world n) p := by
    rcases hp with old | new
    · have he := among_old u h p old.2
      exact (u.smooth _ old.1).congr_of_eventuallyEq
        (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds
    rcases new.1.eq_or_lt with zt | gt
    · let W := {q | 0 < time n q} ∩ u.dom ∩ {q | time n q < T q}
      have wOpen : IsOpen W := by
        have eW : W = {q | 0 < time n q} ∩ downstairs u.dom ∩ {q | time n q < T q} := by
          ext q
          constructor
          · rintro ⟨⟨ht,ho⟩,hc⟩
            exact ⟨⟨ht,Or.inr ho⟩,hc⟩
          · rintro ⟨⟨ht,ho⟩,hc⟩
            exact ⟨⟨ht,omit_neg ht.le ho⟩,hc⟩
        rw [eW]
        exact ((isOpen_lt continuous_const (time n).continuous).inter u.relative).inter
          (isOpen_lt (time n).continuous h.Tcont)
      have wu : ContDiffOn ℝ 1 u.sol W := fun q hq =>
        ((u.smooth q hq.1.2).contDiffAt (world_nhds hq.1.1)).contDiffWithinAt
      have wp : p ∈ W :=
        ⟨⟨(h.positive p).trans_le new.1,h.traceInside p zt.symm new.2⟩,new.2⟩
      have sc := contDiffOn_cut wOpen ((time n).continuous.sub h.Rcont) wu h.smooth.contDiffOn
        (fun q hq z => h.trace q (sub_eq_zero.mp z) hq.2)
      have eF : ({q | time n q - R q < 0} : Set (Space n)).piecewise u.sol V = F := by
        funext q
        change (if time n q - R q < 0 then u.sol q else V q) =
          (if time n q < R q then u.sol q else V q)
        exact if_congr sub_neg rfl rfl
      have sc' : ContDiffAt ℝ 1 F p := by
        rw [← eF]
        exact (sc p wp).contDiffAt (wOpen.mem_nhds wp)
      exact sc'.contDiffWithinAt
    · exact (h.smooth.contDiffAt.congr_of_eventuallyEq (among_new u h p gt)).contDiffWithinAt
  have solves (p : Space n) (hp : p ∈ D) (ht : 0 < time n p) : equation P.A P.D F p := by
    rcases hp with old | new
    · have he := among_old u h p old.2
      simpa only [F,equation,he.eq_of_nhds,he.fderiv_eq] using u.solves p old.1 ht
    · have eF : F p = V p := if_neg (not_lt_of_ge new.1)
      have df : fderiv ℝ F p = fderiv ℝ V p := by
        rcases new.1.eq_or_lt with eq | gt
        · obtain ⟨he,hd⟩ := h.trace p eq.symm new.2
          have ho := h.traceInside p eq.symm new.2
          have du := ((u.smooth p ho).contDiffAt (world_nhds ht)).differentiableAt (by simp)
          have dv := h.smooth.differentiable (by simp) p
          exact (hasFDerivAt_piecewise (S := {q | time n q < R q})
            (hd ▸ du.hasFDerivAt) dv.hasFDerivAt he).fderiv
        · exact (among_new u h p gt).fderiv_eq
      simpa only [equation,eF,df] using h.solves p new.1 new.2
  let d : Development P := {
    dom := D
    sol := F
    nonneg := nonneg
    relative := rel
    initial := initial
    segment := fun p hp s hs => seg p hp s hs
    periodic := periodic
    shift := shift
    safe := safe
    trace := fun p hp => by
      have hR : time n p < R p := by rw [hp]; exact h.positive p
      exact (show F p = u.sol p from if_pos hR).trans (u.trace p hp)
    smooth := smooth
    solves := solves
    complete := causal }
  exact ⟨d,rfl,rfl⟩

/-- The new open patch lies inside the actual greatest development.
This is a germ statement on physical space-time, not a new condition
on a comparison solution. -/
theorem greatest_attach (greatest : Greatest u) {M L : ℝ}
    (hM : 0 < M) (hL : 0 ≤ L) (small : L*M < 1)
    (sR : ∀ p q, R p-R q ≤ L*dist p q)
    (sT : ∀ p q, T p-T q ≤ L*dist p q)
    (edge : OldEdge P.B u.sol u.dom R M)
    (speed : ∀ p, R p ≤ time n p → time n p < T p →
      ∀ w ∈ P.B (V p), ‖w‖ ≤ M)
    (q : Space n) (low : R q < time n q) (high : time n q < T q) :
    q ∈ u.dom ∧ u.sol =ᶠ[𝓝 q] V := by
  obtain ⟨d,hd,hF⟩ := build u h
    (clipped_complete u.complete h.Rcont hM hL small sR sT edge h.traceInside speed)
  have inside (p : Space n) (hp : R p ≤ time n p) (ht : time n p < T p) : p ∈ d.dom := by
    rw [hd]
    exact Or.inr ⟨hp,ht⟩
  refine ⟨(greatest d).1 (inside q low.le high),?_⟩
  filter_upwards [(isOpen_lt h.Rcont (time n).continuous).mem_nhds low,
    (isOpen_lt (time n).continuous h.Tcont).mem_nhds high] with p hp ht
  rw [(greatest d).2 (inside p hp.le ht),hF]
  exact if_neg (not_lt_of_ge hp.le)

end MHDFourCusp.TiltedSeam

#print axioms MHDFourCusp.TiltedSeam.build

#print axioms MHDFourCusp.TiltedSeam.greatest_attach

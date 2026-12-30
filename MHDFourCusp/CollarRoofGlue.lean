import MHDFourCusp.CollarRoofGeometry
import MHDFourCusp.RegularDevelopment

/-! Attach an exterior local solution on the tent above an incoming
roof. The new piece is a development of the original datum, not a
development of the cutoff datum. Agreement on the overlap is the
separate domain-of-dependence comparison step. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.CollarRoof
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary Set Filter
open MHD MHD.CartesianEnergy
open scoped ContDiff Topology
variable {ε : ℝ} {ξ : PressureEnergy.Space → State}
local notation "P" => perturbedProblem ε ξ

def longRoof (R : ℝ → ℝ) : Cauchy.Height := fun x _ => R x

def patchZone (s c r H : ℝ) : Set (Space 2) :=
  {p | s < time 2 p ∧ time 2 p < tent s c r H (longitudinal 2 p)}

theorem long_shift (p : Space 2) (v : ℝ) (j : Fin 2) :
    longitudinal 2 (p+v • e (some j.succ)) = longitudinal 2 p := by
  simp [Cartesian.longitudinal,e,Pi.single_apply,Fin.succ_ne_zero]

theorem time_shift (p : Space 2) (v : ℝ) (j : Fin 2) :
    time 2 (p+v • e (some j.succ)) = time 2 p := by simp [time,e]

theorem admissible_long {R : ℝ → ℝ} (hR : ∀ x, 0 < R x)
    (hs : ∀ x y, R x-R y ≤ |x-y|/2) : Cauchy.Admissible (longRoof R) := by
  refine ⟨fun x _ => hR x,?_,?_⟩
  · intro j p
    exact congrArg R (long_shift p _ j)
  · intro p q
    have h := hs (longitudinal 2 p) (longitudinal 2 q)
    have hd : |longitudinal 2 p - longitudinal 2 q| ≤ dist p q := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist p q (some 0)
    have hn := dist_nonneg (x := p) (y := q)
    exact h.trans (by linarith only [hd,hn])

theorem patchZone_open (s c r H : ℝ) : IsOpen (patchZone s c r H) := by
  have h : Continuous (tent s c r H) := continuous_const.add
    (continuous_const.min (((continuous_const.sub (continuous_id.sub continuous_const).abs)).div_const 2))
  exact (isOpen_lt continuous_const (time 2).continuous).inter
    (isOpen_lt (time 2).continuous (h.comp (longitudinal 2).continuous))

theorem joined_new {R : ℝ → ℝ}
    (hR : ∀ x y, R x-R y ≤ |x-y|/2)
    {s c r H : ℝ} (hr : 0 < r)
    (hslab : ∀ x, |x-c| ≤ r → s < R x)
    {p : Space 2} (hp : p ∈ Cauchy.under (longRoof (joined R s c r H)))
    (ho : p ∉ Cauchy.under (longRoof R)) : p ∈ patchZone s c r H := by
  have h₀ : R (longitudinal 2 p) ≤ time 2 p :=
    not_lt.mp fun h => ho ⟨hp.1,h⟩
  have hl : s ≤ R (c-r) := (hslab _ (by rw [show c-r-c = -r by ring,abs_neg,abs_of_pos hr])).le
  have hu : s ≤ R (c+r) := (hslab _ (by rw [show c+r-c = r by ring,abs_of_pos hr])).le
  have hb : |longitudinal 2 p-c| < r := by
    by_contra! h
    have he := tent_unchanged_outside hR hr.le hl hu h (H := H)
    exact (not_lt.mpr h₀) (he ▸ hp.2)
  have ht : time 2 p < max (R (longitudinal 2 p)) (tent s c r H (longitudinal 2 p)) := hp.2
  exact ⟨(hslab _ hb.le).trans_le h₀,(lt_max_iff.mp ht).resolve_left (not_lt.mpr h₀)⟩

theorem glue_development {R : ℝ → ℝ} (hR : ∀ x, 0 < R x)
    (hSlope : ∀ x y, R x-R y ≤ |x-y|/2)
    {s c r H : ℝ} (hr : 0 < r) (hslab : ∀ x, |x-c| ≤ r → s < R x)
    (u : Development P) (v : Divergence.Field)
    (hold : Cauchy.under (longRoof R) ⊆ u.dom)
    {K : ℝ} (ball : Ball K)
    (hOldBall : MapsTo u.sol (Cauchy.under (longRoof R)) (Metric.closedBall rest K))
    (hNewBall : MapsTo v (patchZone s c r H) (Metric.closedBall rest K))
    (hNewReg : ∀ p ∈ patchZone s c r H, ContDiffAt ℝ 1 v p ∧ equation (P).A (P).D v p)
    (hNewPer : ∀ j p, p ∈ patchZone s c r H → v (p+(P).period j • e (some j.succ)) = v p)
    (hEq : EqOn v u.sol (patchZone s c r H ∩ Cauchy.under (longRoof R))) :
    ∃ d : Development P, d.dom = Cauchy.under (longRoof (joined R s c r H)) ∧
      EqOn d.sol v (d.dom ∩ patchZone s c r H) := by
  classical
  let O := Cauchy.under (longRoof R)
  let Q := patchZone s c r H
  let R' := joined R s c r H
  let D := Cauchy.under (longRoof R')
  let f := fun p => if p ∈ O then u.sol p else v p
  have hS := joined_slope hSlope s c r H
  have hPos (x : ℝ) : 0 < R' x := (hR x).trans_le (le_max_left _ _)
  have adm := admissible_long hPos hS
  have old (p : Space 2) (hp : p ∈ O) : f p = u.sol p := if_pos hp
  have new (p : Space 2) (hp : p ∈ Q) : f p = v p := by
    by_cases h : p ∈ O
    · exact (old p h).trans (hEq ⟨hp,h⟩).symm
    · exact if_neg h
  have safe (p : Space 2) (hp : p ∈ D) : f p ∈ Metric.closedBall rest K := by
    by_cases ho : p ∈ O
    · rw [old p ho]; exact hOldBall ho
    · have hq := joined_new hSlope hr hslab hp ho
      rw [new p hq]; exact hNewBall hq
  have nearO (p : Space 2) (hp : p ∈ O) : O ∈ 𝓝[world 2] p := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨{z | time 2 z < Cauchy.top (longRoof R) z},?_ ,?_⟩
    · exact (isOpen_lt (time 2).continuous (admissible_long hR hSlope).continuous).mem_nhds hp.2
    · intro z hz; exact ⟨hz.2,hz.1⟩
  have nearO' (p : Space 2) (hp : p ∈ O) (ht : 0 < time 2 p) : O ∈ 𝓝 p := by
    have h := nearO p hp
    rwa [nhdsWithin_eq_nhds.mpr (world_nhds ht)] at h
  have complete := complete_below_graph (Cauchy.top (longRoof R'))
    (by norm_num : (0:ℝ) < 7/4) (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num)
    adm.slope (fun p h₁ h₂ => ball.speed ε ξ _ (safe p ⟨h₁,h₂⟩))
  let d : Development P := {
    dom := D
    sol := f
    nonneg := fun _ hp => hp.1
    relative := adm.relative
    initial := fun p hp => ⟨hp.ge,hp.trans_lt (hPos _)⟩
    segment := by
      intro p hp v hv
      change 0 ≤ time 2 (vertical p v) ∧ time 2 (vertical p v) < R' (longitudinal 2 (vertical p v))
      simp only [vertical,FullAtlas.time_event,FullAtlas.long_event]
      exact ⟨hv.1,hv.2.trans_lt hp.2⟩
    periodic := by
      intro j p
      change (0 ≤ time 2 (p+(P).period j • e (some j.succ)) ∧
        time 2 (p+(P).period j • e (some j.succ)) < R' (longitudinal 2 (p+(P).period j • e (some j.succ)))) ↔
        (0 ≤ time 2 p ∧ time 2 p < R' (longitudinal 2 p))
      rw [time_shift,long_shift]
    shift := by
      intro j p hp
      by_cases ho : p ∈ O
      · have hs : p+(P).period j • e (some j.succ) ∈ O := by
          change 0 ≤ time 2 _ ∧ time 2 _ < R (longitudinal 2 _)
          rwa [time_shift,long_shift]
        rw [old p ho,old _ hs]
        exact u.shift j p (hold ho)
      · have hq := joined_new hSlope hr hslab hp ho
        have hs : p+(P).period j • e (some j.succ) ∈ Q := by
          change s < time 2 _ ∧ time 2 _ < tent s c r H (longitudinal 2 _)
          rwa [time_shift,long_shift]
        rw [new p hq,new _ hs]
        exact hNewPer j p hq
    safe := fun p hp => (ball.safe _ (safe p hp)).1
    trace := fun p hp => (old p ⟨hp.ge,hp.trans_lt (hR _)⟩).trans (u.trace p hp)
    smooth := by
      intro p hp
      by_cases ho : p ∈ O
      · exact (u.smooth p (hold ho)).congr_of_eventuallyEq
          (eventually_of_mem (nearO p ho) old) (old p ho)
      · have hq := joined_new hSlope hr hslab hp ho
        exact ((hNewReg p hq).1.congr_of_eventuallyEq
          (eventually_of_mem ((patchZone_open s c r H).mem_nhds hq) new)).contDiffWithinAt
    solves := by
      intro p hp ht
      by_cases ho : p ∈ O
      · have he : f =ᶠ[𝓝 p] u.sol := eventually_of_mem (nearO' p ho ht) old
        rw [equation,he.fderiv_eq,he.eq_of_nhds]
        exact u.solves p (hold ho) ht
      · have hq := joined_new hSlope hr hslab hp ho
        have he : f =ᶠ[𝓝 p] v := eventually_of_mem ((patchZone_open s c r H).mem_nhds hq) new
        rw [equation,he.fderiv_eq,he.eq_of_nhds]
        exact (hNewReg p hq).2
    complete := complete }
  exact ⟨d,rfl,fun p hp => new p hp.2⟩

end MHDFourCusp.CollarRoof

#print axioms MHDFourCusp.CollarRoof.glue_development

import MHDFourCusp.TiltedSeamDevelopment
import MHDFourCusp.Divergence
import SmoothLift
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Pasting a decoded local cylinder along a flat physical disk

The roof is raised on translates by the original periods only.  The new
solution may have much smaller periods; those periods need not preserve
the old trace.  Matching values on the active part of the cut determines
the full first derivative by the physical equation.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp FullBoundary Set Filter Topology
open Cartesian (time spaceProj e)
open Divergence (Point Field dt dx SolvesAt)
open scoped ContDiff

private def periodStep (j : Fin 2) : Point := (2*Real.pi) • e (some j.succ)

private def deck : AddSubgroup Point := AddSubgroup.closure (range periodStep)

private def copies (x : Strip.Point 2) : Set (Strip.Point 2) :=
  (fun w => x + spaceProj 2 w) '' (deck : Set Point)

private theorem center_mem (x : Strip.Point 2) : x ∈ copies x :=
  ⟨0,deck.zero_mem,by simp⟩

private theorem shift_dist (x : Strip.Point 2) (p : Point) {w : Point} (hw : w ∈ deck) :
    Metric.infDist (spaceProj 2 (p+w)) (copies x) ≤ Metric.infDist (spaceProj 2 p) (copies x) := by
  apply (Metric.le_infDist ⟨x,center_mem x⟩).mpr
  rintro _ ⟨q,hq,rfl⟩
  have mem : x + spaceProj 2 (q+w) ∈ copies x := ⟨q+w,deck.add_mem hq hw,rfl⟩
  refine (Metric.infDist_le_dist_of_mem mem).trans_eq ?_
  rw [map_add,map_add,← add_assoc,dist_add_right]

/-- The old period lattice, not the period lattice of the artificial
data, acts on the active part of the flat slice. -/
private theorem deck_trace {P : Problem 2 State} (u : Development P) {v : Field}
    (per : ∀ j, P.period j = 2*Real.pi) (vp : ∀ j, Function.Periodic v (periodStep j))
    {w : Point} (hw : w ∈ deck) :
    time 2 w = 0 ∧ Cartesian.longitudinal 2 w = 0 ∧
      ∀ p, (p + w ∈ u.dom ∧ u.sol (p+w) = v (p+w)) ↔ (p ∈ u.dom ∧ u.sol p = v p) := by
  unfold deck at hw
  induction hw using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    refine ⟨by simp [periodStep,time,e],by simp [periodStep,Cartesian.longitudinal,e],?_⟩
    intro p
    have dom : p + periodStep j ∈ u.dom ↔ p ∈ u.dom := by
      simpa only [periodStep,per] using u.periodic j p
    have val (hp : p ∈ u.dom) : u.sol (p + periodStep j) = u.sol p := by
      simpa only [periodStep,per] using u.shift j p hp
    rw [dom,vp j p]
    exact and_congr_right fun hp => by rw [val hp]
  | one => simp
  | mul a b _ _ ha hb =>
    refine ⟨by rw [map_add,ha.1,hb.1,add_zero],by rw [map_add,ha.2.1,hb.2.1,add_zero],?_⟩
    intro p
    rw [← add_assoc]
    exact (hb.2.2 _).trans (ha.2.2 _)
  | inv a _ ha =>
    refine ⟨by rw [map_neg,ha.1,neg_zero],by rw [map_neg,ha.2.1,neg_zero],?_⟩
    intro p
    simpa only [neg_add_cancel_right] using (ha.2.2 (p + -a)).symm

private def roof (x : Strip.Point 2) (s σ τ : ℝ) (p : Point) : ℝ :=
  s + min (τ/2) (max 0 ((σ/2 - Metric.infDist (spaceProj 2 p) (copies x))/2))

private theorem roof_slope (x : Strip.Point 2) (s σ τ : ℝ) (p q : Point) :
    roof x s σ τ p - roof x s σ τ q ≤ 1/2 * dist p q := by
  have bound : dist (spaceProj 2 q) (spaceProj 2 p) ≤ dist p q := by
    rw [dist_comm p q]
    exact (dist_pi_le_iff dist_nonneg).mpr fun j =>
      (dist_pi_le_iff dist_nonneg).mp le_rfl (some j)
  let d := fun z => Metric.infDist (spaceProj 2 z) (copies x)
  have dd : d q ≤ d p + dist p q :=
    Metric.infDist_le_infDist_add_dist.trans (add_le_add le_rfl bound)
  have nn := dist_nonneg (x := p) (y := q)
  have step : max 0 ((σ/2-d p)/2) ≤ max 0 ((σ/2-d q)/2) + 1/2*dist p q := by
    exact max_le (add_nonneg (le_max_left _ _) (by positivity))
      (by linarith only [dd,le_max_right 0 ((σ/2-d q)/2)])
  unfold roof
  rw [add_sub_add_left_eq_sub,sub_le_iff_le_add]
  change min (τ/2) (max 0 ((σ/2-d p)/2)) ≤ 1/2 * dist p q + min (τ/2) (max 0 ((σ/2-d q)/2))
  rw [add_min]
  exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_left (by positivity)))
    ((min_le_right _ _).trans (step.trans_eq (add_comm _ _)))

private theorem roof_period (x : Strip.Point 2) (s σ τ : ℝ) (p : Point) (j : Fin 2) :
    roof x s σ τ (p + periodStep j) = roof x s σ τ p := by
  have hw : periodStep j ∈ deck := AddSubgroup.subset_closure ⟨j,rfl⟩
  have eq := le_antisymm (shift_dist x p hw)
    (by simpa only [add_neg_cancel_right] using shift_dist x (p + periodStep j) (deck.neg_mem hw))
  unfold roof
  rw [eq]

private theorem project_vertical (p : Point) (t : ℝ) :
    spaceProj 2 (vertical p t) = spaceProj 2 p := by
  funext j
  cases j using Fin.cases with
  | zero => exact FullAtlas.long_event _ _ _
  | succ j => exact congrFun (FullAtlas.transverse_event _ _ _) j

private theorem flat_jet {p : Point} {U V : Field}
    (du : DifferentiableAt ℝ U p) (dv : DifferentiableAt ℝ V p)
    (eu : SolvesAt U p) (ev : SolvesAt V p)
    (trace : ∀ᶠ q in 𝓝 p, time 2 q = time 2 p → U q = V q) :
    fderiv ℝ U p = fderiv ℝ V p := by
  have spatial (j : Fin 3) : fderiv ℝ U p (dx j) = fderiv ℝ V p (dx j) := by
    let γ := fun t : ℝ => p + t • dx j
    have zero : γ 0 = p := by simp [γ]
    have hγ : HasDerivAt γ (dx j) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (dx j)).const_add p
    have eq : U ∘ γ =ᶠ[𝓝 0] V ∘ γ := by
      have tend : Tendsto γ (𝓝 0) (𝓝 p) := zero ▸ hγ.continuousAt.tendsto
      filter_upwards [tend.eventually trace] with t ht
      exact ht (by simp [γ,dx,time,e])
    have hu : HasDerivAt (U ∘ γ) (fderiv ℝ U p (dx j)) 0 :=
      (show HasFDerivAt U (fderiv ℝ U p) (γ 0) by rw [zero]; exact du.hasFDerivAt).comp_hasDerivAt 0 hγ
    have hv : HasDerivAt (V ∘ γ) (fderiv ℝ V p (dx j)) 0 :=
      (show HasFDerivAt V (fderiv ℝ V p) (γ 0) by rw [zero]; exact dv.hasFDerivAt).comp_hasDerivAt 0 hγ
    exact hu.unique (hv.congr_of_eventuallyEq eq)
  have et : fderiv ℝ U p dt = fderiv ℝ V p dt := by
    have h := eu.2
    rw [trace.self_of_nhds rfl,show Divergence.spatial U p = Divergence.spatial V p from
      funext spatial] at h
    exact add_right_cancel (h.trans ev.2.symm)
  apply ContinuousLinearMap.ext
  intro v
  have basis : ∑ j : Option (Fin 3), v j • e j = v := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  rw [← basis,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul]
  cases j with
  | none => exact congrArg (v none • ·) et
  | some j => exact congrArg (v (some j) • ·) (spatial j)

private theorem solves_ambient {P : Problem 2 State}
    (hA : P.A = MHD.longitudinal) (hD : P.D = MHD.transverse) {v : Field} {p : Point} :
    SolvesAt v p ↔ v p ∈ Ω ∧ Cartesian.equation P.A P.D v p := by
  rw [hA,hD,SolvesAt,residual_split]
  rfl

/-- Attach the physical upper cylinder from the values on one real flat
disk. No derivatives on the cut, exterior data or prior overlap are
assumed. The speed bound is only needed inside the local lifespan. -/
theorem flat_attach_in {P : Problem 2 State} {u : Development P} {v : Field}
    {x : Strip.Point 2} {s σ τ : ℝ}
    (greatest : Greatest u) (hΩ : P.Ω ⊆ Ω) (hA : P.A = MHD.longitudinal)
    (hD : P.D = MHD.transverse) (per : ∀ j, P.period j = 2*Real.pi)
    (hs : 0 < s) (hσ : 0 < σ) (hτ : 0 < τ)
    (smooth : ContDiff ℝ 1 v)
    (vp : ∀ j : Fin 2, Function.Periodic v ((2*Real.pi) • e (some j.succ)))
    (base : ∀ p, time 2 p = s → ‖spaceProj 2 p - x‖ < σ/2 →
      p ∈ u.dom ∧ u.sol p = v p)
    (localPDE : ∀ p, |time 2 p - s| < τ → |Cartesian.longitudinal 2 p - x 0| < σ →
      v p ∈ P.Ω ∧ SolvesAt v p ∧ ∀ w ∈ P.B (v p), ‖w‖ ≤ 7/4) :
    ∀ p, s < time 2 p → time 2 p-s < min (τ/2) (σ/16) → ‖spaceProj 2 p - x‖ ≤ 3*σ/8 →
      p ∈ u.dom ∧ u.sol =ᶠ[𝓝 p] v := by
  let T := roof x s σ τ
  have cont : Continuous T := by
    unfold T roof
    exact continuous_const.add (continuous_const.min (continuous_const.max
      ((continuous_const.sub ((Metric.lipschitz_infDist_pt (copies x)).continuous.comp
        (spaceProj 2).continuous)).div_const _)))
  have active (p) (hl : s ≤ time 2 p) (ht : time 2 p < T p) :
      ∃ w ∈ deck, ‖spaceProj 2 (p-w) - x‖ < σ/2 := by
    have pos : 0 < max 0 ((σ/2 - Metric.infDist (spaceProj 2 p) (copies x))/2) :=
      (sub_pos.mpr (hl.trans_lt ht)).trans_le (by
        unfold T roof
        rw [add_sub_cancel_left]
        exact min_le_right _ _)
    have lt := (lt_max_iff.mp pos).resolve_left (lt_irrefl _)
    obtain ⟨_,⟨w,hw,rfl⟩,h⟩ := (Metric.infDist_lt_iff (x := spaceProj 2 p)
      (s := copies x) (r := σ/2) ⟨x,center_mem x⟩).mp (by linarith only [lt])
    refine ⟨w,hw,?_⟩
    rw [map_sub,sub_sub,add_comm (spaceProj 2 w)]
    rwa [dist_eq_norm] at h
  have real (p) (ep : time 2 p = s) (ht : time 2 p < T p) :
      p ∈ u.dom ∧ u.sol p = v p := by
    obtain ⟨w,hw,dist⟩ := active p ep.ge ht
    obtain ⟨zero,_,copy⟩ := deck_trace u per vp hw
    have h := (copy (p-w)).mpr (base _ (by rw [map_sub,zero,sub_zero,ep]) dist)
    simpa only [sub_add_cancel] using h
  have live (p) (hl : s ≤ time 2 p) (ht : time 2 p < T p) :
      v p ∈ P.Ω ∧ SolvesAt v p ∧ ∀ w ∈ P.B (v p), ‖w‖ ≤ 7/4 := by
    obtain ⟨w,hw,dist⟩ := active p hl ht
    apply localPDE
    · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      have cap : T p ≤ s + τ/2 := add_le_add le_rfl (min_le_left _ _)
      linarith only [cap,ht,hτ]
    · have eq := (deck_trace u per vp hw).2.1
      have hh := (norm_le_pi_norm (spaceProj 2 (p-w) - x) 0).trans_lt dist
      change ‖Cartesian.longitudinal 2 (p-w) - x 0‖ < σ/2 at hh
      rw [map_sub,eq,sub_zero,Real.norm_eq_abs] at hh
      exact hh.trans (half_lt_self hσ)
  have jet (p) (ep : time 2 p = s) (ht : time 2 p < T p) :
      u.sol p = v p ∧ fderiv ℝ u.sol p = fderiv ℝ v p := by
    obtain ⟨hp,eq⟩ := real p ep ht
    have pos : 0 < time 2 p := hs.trans_eq ep.symm
    refine ⟨eq,flat_jet (((u.smooth _ hp).contDiffAt (world_nhds pos)).differentiableAt le_rfl)
      (smooth.differentiable le_rfl p)
      ((solves_ambient hA hD).mpr ⟨hΩ (u.safe hp),u.solves p hp pos⟩) (live p ep.ge ht).2.1 ?_⟩
    filter_upwards [(isOpen_lt (time 2).continuous cont).mem_nhds ht] with q hq eq'
    exact (real q (eq'.trans ep) hq).2
  have restart : TiltedSeam.Restart (R := fun _ => s) (T := T) (V := v) u := by
    refine ⟨continuous_const,cont,fun _ => hs,fun _ _ => rfl,?_,fun _ _ => rfl,?_,
      fun p ep ht => (real p ep ht).1,jet,smooth,?_,?_,?_⟩
    · intro p t
      unfold T roof
      rw [project_vertical]
    · intro j p
      rw [per]
      exact roof_period x s σ τ p j
    · exact fun p hl ht => (live p hl ht).1
    · exact fun p hl ht => ((solves_ambient hA hD).mp (live p hl ht).2.1).2
    · intro j p _ _
      rw [per]
      exact vp j p
  have edge : TiltedSeam.OldEdge P.B u.sol u.dom (fun _ => s) (7/4) :=
    fun _ _ _ => Or.inl EventuallyEq.rfl
  intro p hp span dist
  refine TiltedSeam.greatest_attach u restart greatest (by norm_num : (0:ℝ) < 7/4)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (fun q r => by simp [dist_nonneg])
    (roof_slope x s σ τ) edge (fun q hq ht => (live q hq ht).2.2) p hp ?_
  have d : Metric.infDist (spaceProj 2 p) (copies x) ≤ 3*σ/8 :=
    (Metric.infDist_le_dist_of_mem (center_mem x)).trans (by rwa [dist_eq_norm])
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp span
  unfold T roof
  rw [← sub_lt_iff_lt_add']
  exact lt_min h₁ (lt_max_of_lt_right (by linarith only [d,h₂,hσ]))

theorem flat_attach {P : Problem 2 State} {u : Development P} {v : Field}
    {x : Strip.Point 2} {s σ τ : ℝ}
    (greatest : Greatest u) (hΩ : P.Ω = Ω) (hA : P.A = MHD.longitudinal)
    (hD : P.D = MHD.transverse) (per : ∀ j, P.period j = 2*Real.pi)
    (hs : 0 < s) (hσ : 0 < σ) (hτ : 0 < τ)
    (smooth : ContDiff ℝ 1 v)
    (vp : ∀ j : Fin 2, Function.Periodic v ((2*Real.pi) • e (some j.succ)))
    (base : ∀ p, time 2 p = s → ‖spaceProj 2 p - x‖ < σ/2 →
      p ∈ u.dom ∧ u.sol p = v p)
    (localPDE : ∀ p, |time 2 p - s| < τ → |Cartesian.longitudinal 2 p - x 0| < σ →
      SolvesAt v p ∧ ∀ w ∈ P.B (v p), ‖w‖ ≤ 7/4) :
    ∀ p, s < time 2 p → time 2 p-s < min (τ/2) (σ/16) → ‖spaceProj 2 p - x‖ ≤ 3*σ/8 →
      p ∈ u.dom ∧ u.sol =ᶠ[𝓝 p] v := by
  refine flat_attach_in greatest hΩ.le hA hD per hs hσ hτ smooth vp base ?_
  intro p ht hl
  have h := localPDE p ht hl
  exact ⟨hΩ.symm ▸ h.1.1,h⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.flat_attach
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.flat_attach_in

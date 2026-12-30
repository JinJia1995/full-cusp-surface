import MHDFourCusp.TiltedJointPatch
import MHDFourCusp.TiltedJointReachEntry
import MHDFourCusp.TiltedRestart27Line
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# From local physical pressure inverses to a tilted restart

The inverse germs can use the actual solution, which is only periodic on
its own domain. The root selector uses the chart's periodic field. They
are compared on the physical brackets, not outside the development.
At the joining time we use the old chart itself.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression.Tilted
open Cusp Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureRows (Axis label db forward)
open MHD.PressureRows.Chart (atLong atLong_label)
open MHD.PressureEnergy (Box)
open scoped ContDiff

variable {q : PressureRows.Chart} {D : Set Point} {U : Point → State} {c : ℝ}
    {x : Point} {L R f : Point → ℝ} {B b : Box} {g : Point → ℝ}

def pressureWindow (q : PressureRows.Chart) (c : ℝ) (L R : Point → ℝ) : MHDFourCusp.TiltedReach.Window Point :=
  ⟨L,R,fun x a => q.e.ℓ (q.u (atLong x a)) - (label x+c)⟩

/-- Physical coverage and strict wall inequalities are needed up to
the ends of the bracket. Uniqueness itself is only on the open interval. -/
structure Bracket (D : Set Point) (U : Point → State) (q : PressureRows.Chart) (c : ℝ)
    (L R : Point → ℝ) (x : Point) : Prop where
  lo : ContinuousAt L x
  hi : ContinuousAt R x
  live : ∀ a ∈ Icc (L x) (R x), atLong x a ∈ D ∧
    q.u =ᶠ[𝓝 (atLong x a)] U ∧ ContinuousAt U (atLong x a)
  lower : q.e.ℓ (U (atLong x (L x))) < label x+c
  upper : label x+c < q.e.ℓ (U (atLong x (R x)))
  roots : ∃! a, a ∈ Ioo (L x) (R x) ∧ q.e.ℓ (U (atLong x a)) = label x+c

private theorem atLong_cont : Continuous (fun p : Point × ℝ => atLong p.1 p.2) :=
  continuous_fst.add ((continuous_snd.sub (label.continuous.comp continuous_fst)).smul
    continuous_const)

/-- An inverse for the actual solution is also a chart for its periodic
representative at this point. The gauge constant follows from the root. -/
theorem Bracket.represents (h : Bracket D U q c L R x) {a : ℝ}
    (ha : a ∈ Ioo (L x) (R x)) (hr : q.e.ℓ (U (atLong x a)) = label x+c)
    (hs : Smooth (PressureRows.Chart.mk U f q.e) x) (hp : (PressureRows.Chart.mk U f q.e).graph x = atLong x a) :
    Represents D U (position q f) c x ∧ f x ∈ Ioo (L x) (R x) := by
  obtain ⟨inside,field,_⟩ := h.live a (Ioo_subset_Icc_self ha)
  have same : SameChartGerm (PressureRows.Chart.mk U f q.e) (position q f) x :=
    ⟨rfl,EventuallyEq.rfl,by rw [hp]; exact field⟩
  have eq : f x = a := by
    have h₁ := congrArg label hp
    rwa [PressureRows.Chart.graph_label,atLong_label] at h₁
  refine ⟨⟨same.smooth hs,?_,?_,?_⟩,eq.symm ▸ ha⟩
  · obtain ⟨d,hd⟩ := hs.valid.coordinate
    have hv := hd.self_of_nhds
    rw [PressureRows.Chart.U,hp] at hv
    have ed : d = c := add_left_cancel (hv.symm.trans hr)
    filter_upwards [same.value hs,hd] with y hy hlevel
    rw [hy,← ed]
    exact hlevel
  · rw [same.graph.eq_of_nhds,hp]
    exact inside
  · rw [same.graph.eq_of_nhds,hp]
    exact field

/-- The left inverse law is obtained from positive spacing and the
pressure gauge, also on the old side where no new inverse is requested. -/
private theorem pressure_left (h : Represents D U (position q f) c x) :
    ∀ᶠ p : Point × ℝ in 𝓝 (x,f x), (pressureWindow q c L R).residual p.1 p.2 = 0 →
      p.2 = f p.1 := by
  let k := position q f
  have hb : PressureRows.pressureX k.e.ℓ (PressureRows.jetAt k.u (k.graph x)) ≠ 0 := by
    change k.normalLabel (k.graph x) ≠ 0
    rw [k.normalLabel_inv h.smooth.valid]
    exact inv_ne_zero h.smooth.valid.positive.ne'
  obtain ⟨φ,hi,_⟩ := PressureRows.Chart.inverse_of_smooth (n := ∞) k.e c (by decide) h.smooth.physical hb
  let v := PressureRows.Chart.mk k.u φ k.e
  have agree : v.Φ =ᶠ[𝓝 x] f :=
    restart_inverse_agrees h.smooth h.gauge (EventuallyEq.rfl) rfl hi
  have near : Tendsto (fun p : Point × ℝ => atLong p.1 p.2) (𝓝 (x,f x)) (𝓝 (k.graph x)) :=
    atLong_cont.continuousAt.tendsto
  filter_upwards [near.eventually hi.left,
    (continuousAt_fst (p := (x,f x))).tendsto.eventually agree] with p hp he
  intro root
  have hval : k.e.ℓ (k.u (atLong p.1 p.2)) = label p.1+c := sub_eq_zero.mp root
  have hw : forward k.u k.e.ℓ c (atLong p.1 p.2) = p.1 := by
    rw [forward,hval,add_sub_cancel_right,atLong_label,atLong,add_assoc,← add_smul,
      sub_add_sub_cancel,sub_self,zero_smul,add_zero]
  change v.graph (forward k.u k.e.ℓ c (atLong p.1 p.2)) = atLong p.1 p.2 at hp
  rw [hw] at hp
  exact (atLong_label _ _).symm.trans
    ((congrArg label hp.symm).trans ((v.graph_label _).trans he))

theorem Bracket.inverse (h : Bracket D U q c L R x)
    (hf : Represents D U (position q f) c x) (room : f x ∈ Ioo (L x) (R x)) :
    (pressureWindow q c L R).Inverse x f := by
  refine ⟨h.lo,h.hi,hf.smooth.graph.continuousAt,room,?_,?_,?_,pressure_left hf⟩
  · exact hf.gauge.mono fun _ he => sub_eq_zero.mpr he
  · intro a ha
    have field := h.live a ha
    have hu : ContinuousAt q.u (atLong x a) := field.2.2.congr field.2.1.symm
    have hc : ContinuousAt (fun p : Point × ℝ => q.u (atLong p.1 p.2)) (x,a) :=
      hu.comp (f := fun p : Point × ℝ => atLong p.1 p.2) atLong_cont.continuousAt
    exact (q.e.ℓ.continuous.continuousAt.comp hc).sub
      ((label.continuous.continuousAt.comp continuousAt_fst).add continuousAt_const)
  · intro a ha he
    have eq : q.e.ℓ (U (atLong x a)) = label x+c := by
      rw [← (h.live a ha).2.1.self_of_nhds]
      exact sub_eq_zero.mp he
    have ha' : a ∈ Ioo (L x) (R x) := by
      refine ⟨ha.1.lt_of_ne ?_,ha.2.lt_of_ne ?_⟩
      · intro e
        rw [← e] at eq
        exact h.lower.ne eq
      · intro e
        rw [e] at eq
        exact h.upper.ne eq.symm
    refine h.roots.unique ⟨ha',eq⟩ ⟨room,?_⟩
    rw [← (h.live _ (Ioo_subset_Icc_self room)).2.1.self_of_nhds]
    exact hf.gauge.self_of_nhds

/-- The input after the joining slice has exactly the pointwise form
of the smooth pressure restart: no periodic selection is supplied.
The bracket data come from the physical band and the side margins. -/
theorem patch_of_pressure {s t : ℝ} {sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi}
    {hg : Lapse B g} (hs : 0 ≤ s) (hst : s ≤ t)
    (old : (atlas q D U c sub hg).Runs f s)
    (per : ∀ j, Function.Periodic q.u (B.shift j))
    (pl : ∀ j, Function.Periodic L (B.shift j))
    (pr : ∀ j, Function.Periodic R (B.shift j))
    (band : ∀ u ∈ Icc s t, ∀ z : Top.Cell b, Bracket D U q c L R (sectionPoint B g u z))
    (room : ∀ z : Top.Cell b, let x := sectionPoint B g s z
      f x ∈ Ioo (L x) (R x))
    (restart : ∀ u ∈ Ioc s t, ∀ z : Top.Cell b, let x := sectionPoint B g u z
      ∀ a ∈ Ioo (L x) (R x), q.e.ℓ (U (atLong x a)) = label x+c →
        ∃ φ, Smooth (PressureRows.Chart.mk U φ q.e) x ∧ (PressureRows.Chart.mk U φ q.e).graph x = atLong x a) :
    (atlas q D U c sub hg).Patch f s t := by
  refine MHDFourCusp.TiltedReach.Window.patch (W := pressureWindow q c L R) hst ⟨pl,pr,?_⟩ ?_ ?_
  · intro j x a
    have hl : label (x+B.shift j) = label x := by
      rw [map_add,Box.shift,map_smul]
      have hz : label (PressureEnergy.vec (.y j)) = 0 := PressureRows.label_y j
      rw [hz,smul_zero,add_zero]
    have ht : atLong (x+B.shift j) a = atLong x a+B.shift j := by
      simp only [atLong,hl]
      abel
    change q.e.ℓ (q.u (atLong (x+B.shift j) a)) - (label (x+B.shift j)+c) = _
    rw [ht,hl,per j]
    rfl
  · intro z
    have h : Represents D U (position q f) c (sectionPoint B g s z) :=
      old.valid s ⟨hs,le_rfl⟩ z
    exact ⟨room z,sub_eq_zero.mpr h.gauge.self_of_nhds⟩
  · intro u hu z
    have w := band u hu z
    rcases hu.1.eq_or_lt with e|e
    · subst u
      have h := old.valid s ⟨hs,le_rfl⟩ z
      exact ⟨f,h,w.inverse h (room z)⟩
    obtain ⟨a,⟨ha,he⟩,_⟩ := w.roots
    obtain ⟨φ,hφ,eq⟩ := restart u ⟨e,hu.2⟩ z a ha he
    obtain ⟨rep,inside⟩ := w.represents ha he hφ eq
    exact ⟨φ,rep,w.inverse rep inside⟩

end MHDFourCusp.Terminal.EntranceCell.Compression.Tilted
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.Tilted.patch_of_pressure

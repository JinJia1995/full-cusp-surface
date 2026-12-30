import MHDFourCusp.TiltedChartPeriodicTrial
import MHDFourCusp.TiltedChartPropagation
import MHDFourCusp.TiltedChartCoordinates
import MHDFourCusp.TiltedChartEntryOsc
import MHDFourCusp.TiltedChartSection
import MHDFourCusp.TiltedChartBend

/-!
# Four ordered contact-time graphs from open histories of ONE development

Choose one normalized slope bound for the four families. The budgets
of the tilted clocks may depend on this choice, unlike the flat entrance
constants. Only then is the common amplitude made small. No terminal
chart, contact point, minimizer, or choice continuous in slope is assumed.

This is a conditional reduction. In particular the trial integrals,
positive-floor restart and initial budgets must still be established
for the actual perturbed Cauchy data. Mixed angular estimates on
evolved graphs are consequences, not inputs.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology
open FullBoundary (Problem Development)
open FullCover (Angles Slope)
open PressureRows (Chart Axis dy)

structure Setup where
  base : Budget
  c : ℝ
  k : ℝ
  K : ℝ
  floor : 0 < c
  bend : 0 < k
  high : 0 < K
  tolerance : 0 < base.J₀

def Setup.prices (w : Setup) : Prices :=
  ⟨w.c,w.k,2*w.K,1,w.base.J₀,w.base.B₀+1,w.floor,w.bend,mul_pos two_pos w.high,zero_le_one⟩

variable {P : Problem 2 State}

/-- Tests only on the given entrance. The small mixed words follow from
comparison of the original graph with a plane graph through order four. -/
structure Source (u : Development P) (q : Chart) (t₀ ε c k A : ℝ)
    (a b : Strip.Point 2) : Prop where
  smooth : ∀ y : Icc a b, Smooth q (atLabel t₀ y)
  field : ∀ y : Icc a b, q.u =ᶠ[𝓝 (q.graph (atLabel t₀ y))] u.sol
  lower : ∀ y : Icc a b, c*ε^51 ≤ q.J (atLabel t₀ y)
  curve : ∀ y : Icc a b, 2*k ≤ jet [some 0,some 0] q.J (atLabel t₀ y)
  words : ∀ y : Icc a b, EntryWords q (atLabel t₀ y) A (1*ε^53)

theorem Source.restrict {u : Development P} {q : Chart} {t₀ ε c k A : ℝ}
    {a b a' b' : Strip.Point 2} (h : Source u q t₀ ε c k A a b)
    (sub : Icc a' b' ⊆ Icc a b) : Source u q t₀ ε c k A a' b' :=
  ⟨fun y => h.smooth ⟨y,sub y.property⟩,fun y => h.field ⟨y,sub y.property⟩,
    fun y => h.lower ⟨y,sub y.property⟩,fun y => h.curve ⟨y,sub y.property⟩,
    fun y => h.words ⟨y,sub y.property⟩⟩

/-- A single cell for all slopes of this family; different families
can use different cells and different budgets. -/
structure Tested (u : Development P) (q₀ : Chart) (t₀ : ℝ) (i : Family) (ε d : ℝ)
    (w : Setup) (tilted : Budget) where
  a : Strip.Point 2
  b : Strip.Point 2
  r : ℝ
  positive : 0 < r
  left : a 0 = -r
  right : b 0 = r
  lo : ∀ j : Fin 2, a j.succ = 0
  up : ∀ j : Fin 2, b j.succ = 2*Real.pi
  source : Source u q₀ t₀ ε w.c w.k w.K a b
  flat : Trial u q₀ t₀ i ε (fun _ : Icc a b => 1) w.base
  started : 0 < t₀
  periods : ∀ j : Axis, P.period j = 2*Real.pi
  seam : FaceValues (fun y : Icc a b => q₀.Φ (atLabel t₀ y))
  clocks : ∀ (z : Angles) (p : Slope), ‖p‖ ≤ ε*d →
    Trial u q₀ t₀ i ε (fun y : Icc a b => History.speed (ε*d) p (offset z y)) tilted

theorem Setup.cover (w : Setup) (i : Family) {d : ℝ} (hd : w.prices.threshold i ≤ d)
    (tilted : Budget) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
    {t₀ : ℝ} (data : Tested u q₀ t₀ i ε d w tilted),
    ∃ hi T X, hi ≤ 2*ε^50 ∧ ContactGraph u q₀ t₀ (ε*d) data.flat.T hi T X := by
  filter_upwards [w.prices.graph i hd,w.base.sheets i,tilted.sheets i,
    section_margin i w.base tilted,tilted.late_bend i w.bend,
    w.base.entry_osc w.tolerance 1,
    tilted.angular_of_entry i w.prices (show (0:ℝ) < 1 from zero_lt_one) zero_le_one,
    History.well_threshold.{0} i w.prices.floor w.prices.bend w.prices.high
      w.prices.angular (max_le_iff.mp hd).2] with ε solve base give margin bend osc grow window
  intro P u q₀ t₀ data
  obtain ⟨trial,eqT,flatPer⟩ := data.flat.periodic_trial data.lo data.up (fun _ _ _ _ => rfl)
    data.started data.periods data.seam
  choose clocks _time perC using fun z p hp =>
    (data.clocks z p hp).periodic_trial data.lo data.up (faceValues_speed (ε*d) p z)
      data.started data.periods data.seam
  rw [← eqT]
  obtain ⟨flat,ht,hq,hF,hB⟩ := base trial
  choose h time chart map _bound using fun z p hp => give (clocks z p hp)
  have src := data.source
  have entry := trial.angular_entry flatPer data.lo data.up src.smooth src.field src.words
  have oscillation := osc trial data.lo data.up entry
  obtain ⟨l,hl,sectionLow⟩ := margin trial oscillation
  rw [← ht]
  apply solve data.positive data.left data.right data.lo data.up flat h hB
  · intro y
    change w.c*ε^51 ≤ flat.q.J (flat.F (atLabel 0 y))
    rw [hq,hF,trial.clock,zero_mul,add_zero,
      (trial.source_germ y (src.smooth y) (src.field y)).eq_of_nhds]
    exact src.lower y
  · intro y z eq
    change |flat.q.J (flat.F (atLabel 0 y)) - flat.q.J (flat.F (atLabel 0 z))| ≤ w.base.J₀*ε^52
    rw [hq,hF]
    exact oscillation y z eq
  · intro y
    rw [hq,hF]
    exact trial.rate y
  · intro z p hp
    dsimp only
    have last := (h z p hp).last
    rw [time z p hp,chart z p hp,map z p hp] at last
    apply (h z p hp).angular_data data.positive data.left data.right data.lo data.up hl
    · rw [time z p hp,chart z p hp,map z p hp]
      exact sectionLow (clocks z p hp) last
    · rw [time z p hp,chart z p hp,map z p hp]
      exact fun s hs y => ((clocks z p hp).data s hs y).2.2.2.1.self_of_nhds
    · rw [time z p hp,chart z p hp,map z p hp]
      apply bend (clocks z p hp)
      intro y
      rw [(clocks z p hp).source_bend y (src.smooth y) (src.field y)]
      exact src.curve y
    · rw [time z p hp,chart z p hp]
      have per := perC z p hp
      have control := grow (clocks z p hp) per window.2.1 window.2.2.1 hp
        data.positive data.left data.right data.lo data.up (by simpa only [sub_zero] using last.duration)
      have ready : ∀ θ : Angles, ∀ l ∈ Icc (data.a 0) (data.b 0),
          History.AngularEntry (liftedSpacing (clocks z p hp).q t₀) (0,θ,l)
            (w.prices.K/2) (1*ε^53) := by
        rw [show w.prices.K/2 = w.K from mul_div_cancel_left₀ _ two_ne_zero]
        intro θ l mem
        exact (entry θ l mem).congr (trial.lift_germ (clocks z p hp)
          flatPer per data.lo data.up θ mem)
      refine ⟨per,?_⟩
      filter_upwards [Ico_mem_nhdsLT (clocks z p hp).pos] with s hs
      exact fun x hx l hl _ => control ready s hs x hx l (Ioo_subset_Icc_self hl)

/-- T is the delay relative to the corresponding entrance t₀. The
strict order compares *absolute* times at arbitrary transverse labels. -/
structure FourGraphs (u : Development P) (q₀ : Family → Chart) (t₀ : Family → ℝ)
    (ε d : ℝ) (T : Family → Angles → ℝ) (X : Family → Angles → Point) : Prop where
  graphs : ∀ i, ∃ lo hi, 0 < lo ∧ hi ≤ 2*ε^50 ∧
    ContactGraph u (q₀ i) (t₀ i) (ε*d) lo hi (T i) (X i)
  order : ∀ i j : Family, i.index < j.index → ∀ y z,
    t₀ j + T j z < t₀ i + T i y

theorem four_graphs (w : Family → Setup) (A : Family → ℝ) :
    ∃ d₀ > (0:ℝ), ∀ d ≥ d₀, ∀ tilted : Family → Budget,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} (u : Development P)
      (q₀ : Family → Chart) (t₀ : Family → ℝ),
      (∀ i : Family, |t₀ i-i.τ/ε| ≤ A i) →
      (∀ i, Tested u (q₀ i) (t₀ i) i ε d (w i) (tilted i)) →
      ∃ T X, FourGraphs u q₀ t₀ ε d T X := by
  let price := fun i => (w i).prices.threshold i
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image price ⟨Family.leftFast,Finset.mem_univ _⟩
  refine ⟨max 1 (price j),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro d hd tilted
  have high (i) : price i ≤ d :=
    (hj i (Finset.mem_univ _)).trans ((le_max_right _ _).trans hd)
  filter_upwards [entrance_order A,eventually_all.mpr
    (fun i => (w i).cover i (high i) (tilted i))] with ε order ready
  intro P u q₀ t₀ near data
  choose hi T X cap graph using fun i => ready i (data i)
  refine ⟨T,X,fun i => ⟨_,_,(data i).flat.pos,cap i,graph i⟩,?_⟩
  intro i j hij y z
  exact order i j hij _ _ _ _ (near i) (near j)
    ((data i).flat.pos.trans_le ((graph i).bounds y).1)
    (((graph j).bounds z).2.trans (cap j))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.four_graphs

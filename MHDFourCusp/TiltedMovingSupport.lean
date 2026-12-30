import MHDFourCusp.TiltedChartPencil
import MHDFourCusp.TiltedMovingTrace

/-!
# Preserve the supporting trial, label and angular parameter

The first contact time at a prescribed angle is obtained by maximizing
over the disk. Retaining the maximizing parameter is essential when
differentiating the contact time. The physical point is selected on the
same label as the spacing zero used for the support inequality.
-/

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles Slope qCos rate)
open PressureRows (Chart Axis dy db)
open Divergence (dt)
open History (speed)

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {a b : Strip.Point 2} {t₀ ε κ : ℝ} {i : Family} {g : Icc a b → ℝ}

/-- Witnesses returned by the contact construction, on a single common
label cell. In particular the regular limiting ray is kept for the point
in the actual development recorded by the contact graph. -/
structure CenteredPencil (u : Development P) (q₀ : Chart) (t₀ : ℝ) (i : Family)
    (ε κ : ℝ) (w : Budget) (a b : Strip.Point 2) (T : Angles → ℝ) (X : Angles → Point) where
  p : Angles → Slope
  positive : 0 < κ
  small : κ ≤ 1/12
  supports : Supports κ T p
  trial : ∀ z : Angles, Trial u q₀ t₀ i ε
    (fun y : Icc a b => speed κ (p z) (offset z y)) w
  periodic : ∀ z (j : Axis), Function.Periodic (trial z).q.Φ ((2*Real.pi) • dy j)
  sheet : ∀ z : Angles, Sheet u q₀ t₀ i ε (fun y : Icc a b => speed κ (p z) (offset z y))
  stop : ∀ z, (sheet z).T = T z
  time : ∀ z, (sheet z).T = (trial z).T
  chart : ∀ z, (sheet z).q = (trial z).q
  map : ∀ z, (sheet z).F = (trial z).F
  center : Angles → Icc a b
  zero : ∀ z, (sheet z).G (center z) = 0
  phase : ∀ z j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z (center z) j
  anchor : ∀ z, Tendsto (physicalRay (sheet z).q (sheet z).F (center z))
    (𝓝[<] (sheet z).T) (𝓝 (X z))

theorem OpenPencil.tested_subcell {q : Chart} {d : ℝ}
    {w : Setup} {v : Budget} {l h : Strip.Point 2}
    (trials : OpenPencil u q t₀ i ε d w.base v l h)
    (started : 0 < t₀) (periods : ∀ j : Axis, P.period j = 2*Real.pi)
    (per : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j))
    (source : Source u q t₀ ε w.c w.k w.K l h) :
    ∃ data : Tested u q t₀ i ε d w v, Icc data.a data.b ⊆ Icc l h := by
  obtain ⟨a,b,r,hr,sub,left,right,lo,up,⟨flat⟩,clocks⟩ := trials
  exact ⟨⟨a,b,r,hr,left,right,lo,up,source.restrict sub,flat,started,periods,
    faceValues_of_periodic t₀ per,fun z p hp => Classical.choice (clocks z p hp)⟩,sub⟩

theorem speed_at_shift {d : Angles} (per : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = d j)
    (p : Slope) (z : Angles) : speed κ p (d+z) = speed κ p z := by
  have cos (j) : Real.cos (d j) = 1 := (Real.cos_eq_one_iff _).mpr (per j)
  have sin (j) : Real.sin (d j) = 0 := by
    nlinarith only [Real.sin_sq_add_cos_sq (d j),cos j]
  simp [speed,FullCover.rate,qCos,FullCover.dot,Real.sin_add,Real.cos_add,cos,sin]

private theorem label_time (s r : ℝ) (z : Strip.Point 2) :
    Cartesian.time 2 (atLabel s z + r • db) = s := by
  simp [atLabel,Cartesian.time,db,Divergence.dx,dt,Cartesian.e]

theorem Sheet.anchored_impact (h : Sheet u q₀ t₀ i ε g) {y : Icc a b} {y₀ : Angles}
    (hy : h.G y = 0) (hg : g y = 1)
    (per : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset y₀ y j) :
    ∃ x, Impact u q₀ y₀ (t₀+h.T) x ∧
      Tendsto (physicalRay h.q h.F y) (𝓝[<] h.T) (𝓝 x) := by
  obtain ⟨X,Z,R,A,v,d,_,diff,_⟩ := h.dynamics
  obtain ⟨cubic,vec,_,_,fr,out⟩ := d.contact y hy
  have stamp (s : ℝ) : Cartesian.time 2 (physicalRay h.q h.F y s) = t₀+s := by
    unfold physicalRay Chart.graph
    rw [h.clock,hg,mul_one,label_time]
  have pole := (diff.pole y hy)
  refine ⟨limitPoint h.F h.T X y,?_,d.graphLimit y⟩
  refine ⟨?_,?_,fr,out,a,b,y,h.q,h.F,h.T,X,Z,R,A,h.G,v y,
    h.row,h.pos,hy,rfl,d,?_,?_,?_,pole.2.2⟩
  · unfold limitPoint
    rw [h.clock,hg,mul_one,label_time]
  · intro j
    unfold limitPoint
    rw [h.clock]
    simpa [offset,atLabel,dt,db,Divergence.dx,Cartesian.e,Pi.single_apply]
      using per j
  · rwa [← h.row]
  · rwa [← h.row]
  · apply pole.1.congr'
    filter_upwards with s
    rw [stamp,add_sub_add_left_eq_sub]


/-- If the input positions are already periodic the contact construction
retains the selected trials themselves, including their exact order. -/
theorem Setup.cover_periodic (w : Setup) (i : Family) {d : ℝ} (hd : w.prices.threshold i ≤ d)
    (tilted : Budget) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} (data : Tested u q₀ t₀ i ε d w tilted),
    (∀ j : Axis, Function.Periodic data.flat.q.Φ ((2*Real.pi) • dy j)) →
    (∀ z p hp, ∀ j : Axis, Function.Periodic (data.clocks z p hp).q.Φ ((2*Real.pi) • dy j)) →
    ∃ hi T X, hi ≤ 2*ε^50 ∧ ContactGraph u q₀ t₀ (ε*d) data.flat.T hi T X ∧
      ∃ c : CenteredPencil u q₀ t₀ i ε (ε*d) tilted data.a data.b T X,
        ∀ z, c.trial z = data.clocks z (c.p z) (c.supports.size z) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.base.sheets i,tilted.sheets i,
    section_margin i w.base tilted,tilted.late_bend i w.bend,
    w.base.entry_osc w.tolerance 1,
    tilted.angular_of_entry i w.prices (show (0:ℝ) < 1 from zero_lt_one) zero_le_one,
    History.well_threshold.{0} i w.prices.floor w.prices.bend w.prices.high
      w.prices.angular (max_le_iff.mp hd).2] with ε he base give margin bend osc grow window
  intro P u q₀ t₀ data flatPer perC
  let trial := data.flat
  let clocks := data.clocks
  obtain ⟨flat,ht,hq,hF,hB⟩ := base trial
  choose h time chart map _bound using fun z p hp => give (clocks z p hp)
  have src := data.source
  have entry := trial.angular_entry flatPer data.lo data.up src.smooth src.field src.words
  have oscillation := osc trial data.lo data.up entry
  obtain ⟨l,hl,sectionLow⟩ := margin trial oscillation
  have floor (y) : w.prices.c*ε^51 ≤ flat.history.J 0 y := by
    change w.c*ε^51 ≤ flat.q.J (flat.F (atLabel 0 y))
    rw [hq,hF,trial.clock,zero_mul,add_zero,
      (trial.source_germ y (src.smooth y) (src.field y)).eq_of_nhds]
    exact src.lower y
  have dyn : Dynamics u flat.q flat.F flat.T flat.G i ε w.prices.B := by
    rw [show w.prices.B = flat.B from hB.symm]
    exact flat.dynamics
  obtain ⟨hi,ord,narrow,thin⟩ := flat_small_at w.prices.floor (max_le_iff.mp hd).1
    ⟨he.1,he.2.le⟩ flat.history dyn (fun _ => rfl) floor (by
      intro y z eq
      change |flat.q.J (flat.F (atLabel 0 y)) - flat.q.J (flat.F (atLabel 0 z))| ≤ w.base.J₀*ε^52
      rw [hq,hF]
      exact oscillation y z eq) (by
      intro y
      rw [hq,hF]
      exact trial.rate y)
  have angular (z p hp) : AngularData w.prices (h z p hp).q t₀ (h z p hp).T ε (ε*d) data.r z p := by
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

  obtain ⟨_,hk,hκ,hK,budget⟩ := window
  choose p hp _peak contact _point using fun z =>
    hit z he.1 hk hκ data.lo data.up flat (h z) ord narrow thin
      (half_pos (mul_pos (clockFactor_pos i) he.1)) (budget flat.history floor)
      (fun p hp => (h z p hp).open_test he.1 hk hκ hp data.positive data.left data.right
        data.lo data.up hK (angular z p hp))
  choose c zero phase using contact
  let h₀ := fun z => h z (p z) (hp z).le
  let T := fun z => (h₀ z).T
  have one (z) : speed (ε*d) (p z) (offset z (c z)) = 1 :=
    center_speed (phase z) _ (fun _ => rfl)
  choose X hx anchor using fun z => (h₀ z).anchored_impact (zero z) (one z) (phase z)
  have lower (z) (y : Icc data.a data.b) : 1/2 ≤ speed (ε*d) (p z) (offset z y) :=
    (FullCover.torus_rate hk hκ (hp z).le _).1
  have pos (z) (y : Icc data.a data.b) := (by norm_num : (0:ℝ) < 1/2).trans_le (lower z y)
  have support : Supports (ε*d) T p := by
    refine ⟨fun z => (hp z).le,?_⟩
    intro z v
    have cmp := (((h₀ z).agree (h₀ v) (c v) (pos z _) (pos v _)).at_contact
      he.1 (pos z _) (lower v _) (zero v)).1
    have sub : offset z (c v) = offset v (c v) + (v-z) := by
      funext j
      simp only [offset,Pi.add_apply,Pi.sub_apply]
      ring
    change T z * speed (ε*d) (p z) (offset z (c v)) ≤ T v * speed (ε*d) (p v) (offset v (c v)) at cmp
    rw [one v,mul_one,sub,speed_at_shift (phase v)] at cmp
    exact cmp
  have bounds (z) : T z ∈ Icc flat.T hi := by
    have first := ((flat.agree (h₀ z) (c z) zero_lt_one (pos z _)).at_contact
      he.1 zero_lt_one (lower z _) (zero z)).1
    change flat.T * 1 ≤ T z * speed (ε*d) (p z) (offset z (c z)) at first
    rw [one z,mul_one,mul_one] at first
    obtain ⟨l',hl',value⟩ := thin
    obtain ⟨y,hy,eq⟩ := torus_label data.lo data.up hl' z 0
    have cap := (flat.agree (h₀ z) y zero_lt_one (pos z y)).flat_upper he.1 (pos z y)
      (FullCover.torus_rate hk hκ (hp z).le _).2 ord (value y hy)
    change T z * speed (ε*d) (p z) (offset z y) ≤ hi at cap
    have unit : speed (ε*d) (p z) (offset z y) = 1 := (eq (ε*d) (p z)).trans
      (by simp [FullCover.rate,qCos,FullCover.dot])
    rw [unit,mul_one] at cap
    exact ⟨first,cap⟩
  have cap : hi ≤ 2*ε^50 := by
    have ht' : flat.T ≤ (51/49)*ε^50 := by simpa only [sub_zero] using flat.last.duration
    change hi < flat.T*(1+ε*d/20) at narrow
    linarith only [narrow,ht',mul_le_mul_of_nonneg_left hκ flat.pos.le,flat.pos]
  refine ⟨hi,T,X,cap,?_,⟨p,hk,hκ,support,fun z => clocks z (p z) (hp z).le,
    fun z => perC z (p z) (hp z).le,h₀,fun _ => rfl,fun z => time z (p z) (hp z).le,
    fun z => chart z (p z) (hp z).le,fun z => map z (p z) (hp z).le,c,zero,phase,anchor⟩,fun _ => rfl⟩
  change ContactGraph u q₀ t₀ (ε*d) trial.T hi T X
  rw [← ht]
  exact ⟨bounds,support.periodic,support.bound (fun z => (h₀ z).pos) (fun z => (bounds z).2),hx⟩

/-- The same quantifiers as the open-trial covering, retaining the
specific histories and labels used to produce its conclusions. -/
theorem Setup.cover_supported (w : Setup) (i : Family) {d : ℝ} (hd : w.prices.threshold i ≤ d)
    (tilted : Budget) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} (data : Tested u q₀ t₀ i ε d w tilted),
    ∃ hi T X, hi ≤ 2*ε^50 ∧ ContactGraph u q₀ t₀ (ε*d) data.flat.T hi T X ∧
      Nonempty (CenteredPencil u q₀ t₀ i ε (ε*d) tilted data.a data.b T X) := by
  filter_upwards [w.cover_periodic i hd tilted] with ε build
  intro P u q₀ t₀ data
  obtain ⟨trial,eqT,flatPer⟩ := data.flat.periodic_trial data.lo data.up (fun _ _ _ _ => rfl)
    data.started data.periods data.seam
  choose clocks _time perC using fun z p hp =>
    (data.clocks z p hp).periodic_trial data.lo data.up (faceValues_speed (ε*d) p z)
      data.started data.periods data.seam
  let lifted : Tested u q₀ t₀ i ε d w tilted := { data with flat := trial, clocks := clocks }
  obtain ⟨hi,T,X,cap,graph,center,_⟩ := build lifted flatPer perC
  refine ⟨hi,T,X,cap,?_,⟨center⟩⟩
  rw [← eqT]
  exact graph

#print axioms Setup.cover_periodic
#print axioms OpenPencil.tested_subcell
#print axioms Setup.cover_supported
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

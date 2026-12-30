import MHDFourCusp.TiltedChartTrial
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Periodic representatives of open pressure histories

The trial fixes no function outside its rays. We first propagate agreement
of germs between opposite faces, then choose a globally periodic representative
without changing the germ at *any* point of the open history. The construction
of the representative works for arbitrary target types.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart Axis D db dy label)
open Divergence (dt)
open FullCover (Angles Slope)
open scoped ContDiff

local notation "τ" => (2*Real.pi)

/-- Invariance is required only from one wall to the other. -/
structure TorusCell (R : Set Point) : Prop where
  bounds : ∀ j : Axis, ∀ x ∈ R, x (some j.succ) ∈ Icc 0 τ
  low : ∀ j : Axis, ∀ x ∈ R, x (some j.succ) = 0 → x + τ • dy j ∈ R
  high : ∀ j : Axis, ∀ x ∈ R, x (some j.succ) = τ → x - τ • dy j ∈ R

namespace TorusCell
variable {R : Set Point} {Y : Type*} {f g : Point → Y}

def Seam (R : Set Point) (f : Point → Y) : Prop :=
  ∀ j : Axis, ∀ x ∈ R, x (some j.succ) = 0 →
    (fun p => f (p + τ • dy j)) =ᶠ[𝓝 x] f

theorem Seam.congr (h : Seam R f) (cell : TorusCell R)
    (eq : ∀ x ∈ R, g =ᶠ[𝓝 x] f) : Seam R g := by
  intro j x hx lo
  have add : Tendsto (fun p => p + τ • dy j) (𝓝 x) (𝓝 (x + τ • dy j)) :=
    (continuous_id.add continuous_const).continuousAt
  exact ((eq _ (cell.low j x hx lo)).comp_tendsto add).trans
    ((h j x hx lo).trans (eq x hx).symm)

private theorem ht : 0 < τ := by positivity

private def wrap (j : Axis) (f : Point → Y) (x : Point) :=
  f (x + (toIcoMod ht 0 (x (some j.succ)) - x (some j.succ)) • dy j)

private theorem turn_coord (j : Axis) : (τ • dy j) (some j.succ) = τ := by
  simp [dy,Divergence.dx,Cartesian.e]

private theorem wrap_periodic (j : Axis) (f : Point → Y) :
    Function.Periodic (wrap j f) (τ • dy j) := by
  intro x
  simp only [wrap,Pi.add_apply,turn_coord,toIcoMod_add_right,add_assoc,← add_smul]
  rw [show τ + (toIcoMod ht 0 (x (some j.succ)) - (x (some j.succ) + τ)) =
      toIcoMod ht 0 (x (some j.succ)) - x (some j.succ) by ring]

private theorem wrap_preserves {i j : Axis} (hij : i ≠ j)
    (hf : Function.Periodic f (τ • dy i)) :
    Function.Periodic (wrap j f) (τ • dy i) := by
  intro x
  have hz : (τ • dy i) (some j.succ) = 0 := by
    simp [dy,Divergence.dx,Cartesian.e,Pi.single_apply,hij.symm]
  simp only [wrap,Pi.add_apply,hz,add_zero]
  rw [add_right_comm,hf]

private theorem wrap_germ (cell : TorusCell R) (h : Seam R f) (j : Axis) (x : Point)
    (hx : x ∈ R) : wrap j f =ᶠ[𝓝 x] f := by
  let a := fun p : Point => p (some j.succ)
  have ha : ContinuousAt a x := (continuous_apply _).continuousAt
  have hw : a x ∈ Icc 0 τ := cell.bounds j x hx
  have below : ∀ᶠ p in 𝓝 x, a p < 0 → f (p + τ • dy j) = f p := by
    rcases hw.1.eq_or_lt with he|hp
    · exact (h j x hx he.symm).mono fun _ e _ => e
    · filter_upwards [ha.eventually (lt_mem_nhds hp)] with p hh lt using (lt.asymm hh).elim
  have above : ∀ᶠ p in 𝓝 x, τ ≤ a p → f (p - τ • dy j) = f p := by
    rcases hw.2.eq_or_lt with he|hp
    · have low : (x - τ • dy j) (some j.succ) = 0 := by
        rw [Pi.sub_apply,turn_coord,show x (some j.succ) = τ from he,sub_self]
      have sub : Tendsto (fun p => p - τ • dy j) (𝓝 x) (𝓝 (x - τ • dy j)) :=
        (continuous_id.sub continuous_const).continuousAt
      filter_upwards [sub.eventually (h j _ (cell.high j x hx he) low)] with p hp _
      simpa only [sub_add_cancel] using hp.symm
    · filter_upwards [ha.eventually (gt_mem_nhds hp)] with p hh ge using (not_le_of_gt hh ge).elim
  have inside : a x ∈ Ioo (-τ) (τ+τ) :=
    ⟨(neg_neg_of_pos ht).trans_le hw.1,hw.2.trans_lt (lt_add_of_pos_right _ ht)⟩
  filter_upwards [below,above,ha.eventually (isOpen_Ioo.mem_nhds inside)] with p lo up hp
  change f (p + (toIcoMod ht 0 (a p) - a p) • dy j) = f p
  have norm (v : ℝ) (hv : v ∈ Ico 0 τ) : toIcoMod ht 0 v = v :=
    (toIcoMod_eq_self ht).mpr (by simpa only [zero_add] using hv)
  by_cases h₀ : a p < 0
  · rw [← toIcoMod_add_right, norm _ ⟨by linarith only [hp.1],by linarith only [h₀]⟩,
      add_sub_cancel_left]
    exact lo h₀
  by_cases h₁ : a p < τ
  · rw [norm _ ⟨le_of_not_gt h₀,h₁⟩,sub_self,zero_smul,add_zero]
  · rw [← toIcoMod_sub,norm _ ⟨sub_nonneg.mpr (le_of_not_gt h₁),by linarith only [hp.2]⟩,
      sub_right_comm,sub_self,zero_sub,neg_smul,← sub_eq_add_neg]
    exact up (le_of_not_gt h₁)

/-- Periodize both coordinates successively. The first replacement
preserves the full germ at the corners used by the second replacement. -/
theorem periodize (cell : TorusCell R) (h : Seam R f) :
    ∃ g : Point → Y, (∀ j : Axis, Function.Periodic g (τ • dy j)) ∧
      ∀ x ∈ R, g =ᶠ[𝓝 x] f := by
  have h₀ := wrap_germ cell h 0
  have h₁ := wrap_germ cell (h.congr cell h₀) 1
  refine ⟨wrap 1 (wrap 0 f),?_,fun x hx => (h₁ x hx).trans (h₀ x hx)⟩
  rw [Fin.forall_fin_two]
  exact ⟨wrap_preserves (by decide) (wrap_periodic 0 f),wrap_periodic 1 _⟩

end TorusCell

private def translate (q : Chart) (v : Point) : Chart :=
  ⟨fun x => q.u (x+v),fun x => q.Φ (x+v),q.e⟩

private theorem translate_graph (q : Chart) {v : Point} (hv : label v = 0) (x : Point) :
    (translate q v).graph x + v = q.graph (x+v) := by
  simp only [Chart.graph,translate,map_add,hv,add_zero]
  rw [add_right_comm]

private theorem translate_smooth {q : Chart} {x v : Point} (hv : label v = 0)
    (h : Smooth q (x+v)) : Smooth (translate q v) x := by
  let q' := translate q v
  have graph := translate_graph q hv x
  have U (y : Point) : q'.U y = q.U (y+v) :=
    congrArg q.u (translate_graph q hv y)
  have args : q'.args x = q.args (x+v) := by
    unfold Chart.args
    rw [U]
    simp only [Chart.K,D,q',translate,fderiv_comp_add_right]
  have φ : ContDiffAt ℝ ∞ q'.Φ x :=
    h.graph.comp x (f := fun y => y+v) (contDiffAt_id.add contDiffAt_const)
  have ambient : ContDiffAt ℝ ∞ q'.u (q'.graph x) := by
    have H := h.physical
    rw [← graph] at H
    exact H.comp _ (f := fun y => y+v) (contDiffAt_id.add contDiffAt_const)
  change Smooth q' x
  refine ⟨⟨ambient.of_le (by decide),?_,φ.of_le (by decide),?_,?_,?_⟩,ambient,φ,?_,?_⟩
  · have path : Tendsto (fun y => y+v) (𝓝 (q'.graph x)) (𝓝 (q.graph (x+v))) := by
      rw [← graph]
      exact (continuous_id.add continuous_const).continuousAt
    filter_upwards [path.eventually h.valid.physical] with y hy
    have space : Divergence.spatial q'.u y = Divergence.spatial q.u (y+v) := by
      funext k
      simp only [Divergence.spatial,q',translate,fderiv_comp_add_right]
    unfold Divergence.SolvesAt
    rw [space]
    simpa only [Divergence.SolvesAt,q',translate,fderiv_comp_add_right] using hy
  · simpa only [Chart.J,D,q',translate,fderiv_comp_add_right] using h.valid.positive
  · obtain ⟨c,hc⟩ := h.valid.coordinate
    have path : Tendsto (fun y => y + v) (𝓝 x) (𝓝 (x+v)) :=
      (continuous_id.add continuous_const).continuousAt
    refine ⟨c,?_⟩
    filter_upwards [path.eventually hc] with y hy
    rw [U]
    simpa only [map_add,hv,add_zero] using hy
  · rw [args]; exact h.valid.eigen
  · rw [args]; exact h.speed
  · rw [args]; exact h.vector


/-- The translation in the spatial label coordinates. -/
def labelStep (j : Axis) : Strip.Point 2 := τ • (Pi.single j.succ 1 : Strip.Point 2)

/-- Only a value comparison at pairs of labels in the closed cell. -/
def FaceValues {a b : Strip.Point 2} (f : Icc a b → ℝ) : Prop :=
  ∀ j : Axis, ∀ y y' : Icc a b, y'.val = y.val + labelStep j → f y' = f y

theorem label_turn (j : Axis) (t : ℝ) (y : Strip.Point 2) :
    atLabel t (y + labelStep j) = atLabel t y + τ • dy j := by
  rw [atLabel,labelStep,map_add,map_smul,Cartesian.spatial_single,← add_assoc]
  rfl

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart} {a b : Strip.Point 2}
  {t₀ ε : ℝ} {i : Family} {g : Icc a b → ℝ} {w : Budget}

theorem faceValues_of_periodic {q : Chart} (t : ℝ)
    (per : ∀ j : Axis, Function.Periodic q.Φ (τ • dy j)) :
    FaceValues (fun y : Icc a b => q.Φ (atLabel t y)) := by
  intro j y y' he
  dsimp only
  rw [he,label_turn,per]

theorem faceValues_speed (κ : ℝ) (p : Slope) (z : Angles) :
    FaceValues (fun y : Icc a b => History.speed κ p (offset z y)) := by
  intro j y y' he
  have read (u : Icc a b) :
      History.speed κ p (offset z u) = 1 + 1 * torusProfile z κ p (atLabel 0 u) := by
    simpa only [one_mul,one_smul] using (torusProfile_rate z κ p 1 0 u).symm
  dsimp only
  rw [read y',read y,he,label_turn,torusProfile_periodic]

namespace Trial
variable (d : Trial u q₀ t₀ i ε g w)

/-- The chart coordinates tested by the open history, not their physical images. -/
def tube : Set Point :=
  {x | ∃ s ∈ Ico 0 d.T, ∃ y : Icc a b, atLabel (t₀+s*g y) y = x}

private theorem active {s : ℝ} (hs : s ∈ Ico 0 d.T) (y : Icc a b) :
    let x := atLabel (t₀+s*g y) y
    Smooth d.q x ∧ d.q.graph x ∈ u.dom ∧ d.q.u =ᶠ[𝓝 (d.q.graph x)] u.sol := by
  have h := d.data s hs y
  simp only [d.clock] at h
  exact ⟨h.1,h.2.2.2.2⟩

/-- Propagate the initial equality up the two walls. Agreement of the
physical solutions is needed only near meetings in the open development. -/
theorem wall_germ (ht : 0 < t₀) {j : Axis} (period : P.period j = τ)
    {y y' : Icc a b} (pair : y'.val = y.val + labelStep j) (same : g y' = g y)
    (init : q₀.Φ (atLabel t₀ y') = q₀.Φ (atLabel t₀ y))
    {s : ℝ} (hs : s ∈ Ico 0 d.T) :
    (fun x => d.q.Φ (x+τ • dy j)) =ᶠ[𝓝 (atLabel (t₀+s*g y) y)] d.q.Φ := by
  let v := τ • dy j
  let p := fun t : ℝ => atLabel (t₀+t*g y) y
  have hv : label v = 0 := by simp [v]
  have path : Continuous p :=
    ((continuous_const.add (continuous_id.mul continuous_const)).smul
      continuous_const).add continuous_const
  have shift (t : ℝ) : atLabel (t₀+t*g y') y' = p t + v := by
    rw [same,pair,label_turn]
  have right (t) (h : t ∈ Icc 0 s) :
      Smooth d.q (p t + v) ∧ d.q.graph (p t + v) ∈ u.dom ∧
        d.q.u =ᶠ[𝓝 (d.q.graph (p t + v))] u.sol := by
    rw [← shift t]
    exact d.active ⟨h.1,h.2.trans_lt hs.2⟩ y'
  have start : d.q.Φ (p 0) = (translate d.q v).Φ (p 0) := by
    change d.q.Φ (p 0) = d.q.Φ (p 0 + v)
    rw [← shift]
    simp only [p,zero_mul,add_zero,d.initial,init]
  symm
  refine chart_overlap_germ (q := d.q) (q' := translate d.q v) (p := p)
    hs.1 path rfl start (fun _ h => (d.active ⟨h.1,h.2.trans_lt hs.2⟩ y).1)
    (fun t h => translate_smooth hv (right t h).1) ?_
  intro t h meet
  have ha := d.active (s := t) ⟨h.1,h.2.trans_lt hs.2⟩ y
  have stamp : 0 < t₀+t*g y := by
    rcases le_total 0 (g y) with hg|hg
    · exact add_pos_of_pos_of_nonneg ht (mul_nonneg h.1 hg)
    · exact (d.positive y).trans_le (add_le_add_left
        (mul_le_mul_of_nonpos_right (h.2.trans hs.2.le) hg) _)
  have physical : 0 < Cartesian.time 2 (d.q.graph (p t)) := by
    simp [Chart.graph,p,atLabel,Cartesian.time,db,Divergence.dx,dt,Cartesian.e,stamp]
  have inside : ∀ᶠ x in 𝓝 (d.q.graph (p t)), x ∈ u.dom :=
    u.nhds_of_pos ha.2.1 physical
  have matchPoint : d.q.graph (p t) + v = d.q.graph (p t+v) := by
    rw [meet]
    exact translate_graph d.q hv _
  have add : Tendsto (fun x => x+v) (𝓝 (d.q.graph (p t))) (𝓝 (d.q.graph (p t+v))) := by
    rw [← matchPoint]
    exact (continuous_id.add continuous_const).continuousAt
  filter_upwards [ha.2.2,inside,add.eventually (right t h).2.2] with x hx hx' hxv
  have per : u.sol (x+v) = u.sol x := by
    simpa only [period] using u.shift j x hx'
  exact hx.trans (per.symm.trans hxv.symm)


private theorem angle_coord (t : ℝ) (y : Strip.Point 2) (j : Axis) :
    atLabel t y (some j.succ) = y j.succ := by
  simp [atLabel,dt,Cartesian.e]

private theorem move_label (j : Axis) (y : Icc a b) (c : ℝ)
    (h : y.val j.succ + c ∈ Icc (a j.succ) (b j.succ)) :
    y.val + c • (Pi.single j.succ 1 : Strip.Point 2) ∈ Icc a b := by
  have bound (k : Fin 3) :
      (y.val + c • (Pi.single j.succ 1 : Strip.Point 2)) k ∈ Icc (a k) (b k) := by
    by_cases e : k = j.succ
    · subst k
      simpa using h
    · simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne e,smul_zero,add_zero]
      exact ⟨y.property.1 k,y.property.2 k⟩
  exact ⟨fun k => (bound k).1,fun k => (bound k).2⟩

variable (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = τ)
  (lapse : FaceValues g)

private theorem next_label (j : Axis) (y : Icc a b) (hy : y.val j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = τ) : y.val + labelStep j ∈ Icc a b := by
  apply move_label
  rw [hy,zero_add,← up j]
  exact right_mem_Icc.mpr ((y.property.1 _).trans (y.property.2 _))

include lo up lapse in
theorem torus_cell : TorusCell d.tube := by
  constructor
  · rintro j _ ⟨s,hs,y,rfl⟩
    rw [angle_coord,← lo j,← up j]
    exact ⟨y.property.1 _,y.property.2 _⟩
  · rintro j _ ⟨s,hs,y,rfl⟩ h
    rw [angle_coord] at h
    let y' : Icc a b := ⟨_,next_label j y h up⟩
    refine ⟨s,hs,y',?_⟩
    rw [lapse j y y' rfl]
    exact label_turn j _ _
  · rintro j _ ⟨s,hs,y,rfl⟩ h
    rw [angle_coord] at h
    have hy : y.val - labelStep j ∈ Icc a b := by
      rw [labelStep,sub_eq_add_neg,← neg_smul]
      apply move_label
      rw [h,add_neg_cancel,← lo j]
      exact left_mem_Icc.mpr ((y.property.1 _).trans (y.property.2 _))
    let y' : Icc a b := ⟨_,hy⟩
    have eq : y.val = y'.val + labelStep j := (sub_add_cancel _ _).symm
    refine ⟨s,hs,y',?_⟩
    rw [lapse j y' y eq,eq,label_turn,add_sub_cancel_right]

include up lapse in
theorem seam (ht : 0 < t₀) (period : ∀ j : Axis, P.period j = τ)
    (init : FaceValues (fun y : Icc a b => q₀.Φ (atLabel t₀ y))) :
    TorusCell.Seam d.tube d.q.Φ := by
  rintro j _ ⟨s,hs,y,rfl⟩ h
  rw [angle_coord] at h
  let y' : Icc a b := ⟨_,next_label j y h up⟩
  exact d.wall_germ ht (period j) (y := y) (y' := y') rfl
    (lapse j y y' rfl) (init j y y' rfl) hs

include lo up lapse in
/-- There is no global constraint on the values originally chosen outside
the rays. Replace them periodically, keeping every germ used by the trial. -/
theorem periodic_representative (ht : 0 < t₀) (period : ∀ j : Axis, P.period j = τ)
    (init : FaceValues (fun y : Icc a b => q₀.Φ (atLabel t₀ y))) :
    ∃ φ : Point → ℝ, (∀ j : Axis, Function.Periodic φ (τ • dy j)) ∧
      ∀ s ∈ Ico 0 d.T, ∀ y : Icc a b, φ =ᶠ[𝓝 (d.F (atLabel s y))] d.q.Φ := by
  obtain ⟨φ,hφ,germ⟩ := (d.torus_cell lo up lapse).periodize (d.seam up lapse ht period init)
  refine ⟨φ,hφ,?_⟩
  intro s hs y
  rw [d.clock]
  exact germ _ ⟨s,hs,y,rfl⟩

end Trial
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

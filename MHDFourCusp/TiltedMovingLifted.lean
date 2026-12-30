import MHDFourCusp.TiltedMovingCommon
import MHDFourCusp.EntranceCellPeriodic

/-!
# Periodic representatives for position and the full joint field

Use the already constructed periodic representative of the actual
development. Equality of germs is proved only at strictly positive
physical times in its domain. In particular the representative's values
outside this domain have no role in the regularity of the left trace.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7400
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles Slope)
open FullSine (X)
open PressureRows (Chart Axis dy D db)
open Divergence (dt)
open CartesianEnergy (perturbedProblem)
open Terminal.EntranceCell (physical physical_germ physical_periodic)
open History (speed)
open scoped ContDiff

variable {ε t₀ κ : ℝ} {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    {a b : Strip.Point 2} {q q' q₀ : Chart} {i : Family} {w : Budget}
    {z : Angles} {p : Slope} {T : Angles → ℝ} {Y : Angles → Point}

namespace Lifted

def point (t₀ : ℝ) (v : X) := atLabel (t₀+v.1) (Fin.cases v.2.2 v.2.1)

def lift {E : Type*} (t₀ : ℝ) (f : Point → E) (v : X) := f (point t₀ v)

theorem point_smooth (t₀ : ℝ) : ContDiff ℝ ∞ (point t₀) := by
  have lab : ContDiff ℝ ∞ (fun v : X => (Fin.cases v.2.2 v.2.1 : Strip.Point 2)) := by
    apply contDiff_pi.mpr
    intro j
    cases j using Fin.cases with
    | zero => exact contDiff_snd.snd
    | succ j => exact (contDiff_apply ℝ ℝ j).comp contDiff_snd.fst
  exact ((contDiff_const.add contDiff_fst).smul contDiff_const).add
      ((Cartesian.spatial 2).contDiff.comp lab)

def side (y : Strip.Point 2) : Angles := fun j => y j.succ

theorem direct (t₀ t : ℝ) (y : Strip.Point 2) :
    point t₀ (t,side y,y 0) = atLabel (t₀+t) y := by
  have eq : (Fin.cases (y 0) (side y) : Strip.Point 2) = y := by
    funext j
    cases j using Fin.cases <;> rfl
  change atLabel _ (Fin.cases (y 0) (side y)) = _
  rw [eq]

/-- This translation acts on the full physical coordinates. -/
theorem lift_period {E : Type*} {f : Point → E}
    (per : ∀ j : Axis, Function.Periodic f ((2*Real.pi) • dy j))
    {d : Angles} (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = d j) :
    Function.Periodic (lift t₀ f) ((0,d,0) : X) := by
  let step (j : Axis) : X := (0,(2*Real.pi) • (Pi.single j 1 : Angles),0)
  have turn (j : Axis) : Function.Periodic (lift t₀ f) (step j) := by
    intro v
    have eq : point t₀ (v+step j) = point t₀ v + (2*Real.pi) • dy j := by
      funext k
      cases k with
      | none => simp [point,step,atLabel,dt,dy,Divergence.dx,Cartesian.e]
      | some k =>
        cases k using Fin.cases with
        | zero => simp [point,step,atLabel,dt,dy,Divergence.dx,Cartesian.e]
        | succ k =>
          simp [point,step,atLabel,dt,dy,Divergence.dx,Cartesian.e,Pi.single_apply]
    rw [lift,eq,per j]
    rfl
  choose n hn using phase
  have split : ((0,d,0) : X) = n 0 • step 0 + n 1 • step 1 := by
    ext j
    · simp [step]
    · fin_cases j <;> simp [step,Pi.single_apply,← hn] <;> ring
    · simp [step]
  rw [split]
  exact ((turn 0).zsmul _).add_period ((turn 1).zsmul _)

theorem centered {E : Type*} {f : Point → E}
    (per : ∀ j : Axis, Function.Periodic f ((2*Real.pi) • dy j))
    {y : Icc a b} (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j)
    (t : ℝ) :
    lift t₀ f (t,z,y.val 0) = f (atLabel (t₀+t) y) := by
  have h := lift_period (t₀ := t₀) per phase (t,z,y.val 0)
  have eq : (t,z,y.val 0) + ((0,offset z y,0) : X) = (t,side y.val,y.val 0) := by
    ext j <;> simp [offset,side]
  rw [eq,lift,direct] at h
  exact h.symm

def representative (u : Development (perturbedProblem ε ξ)) (q : Chart) : Chart :=
  ⟨Terminal.EntranceCell.physical u,q.Φ,q.e⟩

def pair (u : Development (perturbedProblem ε ξ)) (q : Chart) (x : Point) :=
  (q.Φ x,state (representative u q) x)

private theorem state_germ {x : Point}
    (hΦ : q.Φ =ᶠ[𝓝 x] q'.Φ) (he : q.e = q'.e) (hv : q.U =ᶠ[𝓝 x] q'.U) :
    state q =ᶠ[𝓝 x] state q' := by
  filter_upwards [hΦ.eventuallyEq_nhds,hv.eventuallyEq_nhds] with z hz hu
  simp only [state,pack,Chart.data,Chart.V,Chart.J,Chart.K,Chart.W,Chart.args,
    D,hz.fderiv_eq (𝕜 := ℝ),hu.fderiv_eq (𝕜 := ℝ),hu.eq_of_nhds,he]

theorem actual_germ {x : Point} (sm : Smooth q x) (mem : q.graph x ∈ u.dom)
    (pos : 0 < Cartesian.time 2 (q.graph x)) (field : q.u =ᶠ[𝓝 (q.graph x)] u.sol) :
    state (representative u q) =ᶠ[𝓝 x] state q := by
  have e := (physical_germ u mem pos).trans field.symm
  have hv : (representative u q).U =ᶠ[𝓝 x] q.U :=
    e.comp_tendsto sm.valid.graph_smooth.continuousAt.tendsto
  exact state_germ EventuallyEq.rfl rfl hv

theorem pair_eq {x : Point} (u : Development (perturbedProblem ε ξ))
    (hΦ : q.Φ =ᶠ[𝓝 x] q'.Φ) (he : q.e = q'.e) :
    pair u q x = pair u q' x := by
  have hv : (representative u q).U =ᶠ[𝓝 x] (representative u q').U := by
    filter_upwards [hΦ] with z hz
    simp only [representative,Chart.U,Chart.graph,hz]
  exact Prod.ext hΦ.self_of_nhds (state_germ (q := representative u q) (q' := representative u q') hΦ he hv).self_of_nhds

private theorem period_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {v : Point} (per : Function.Periodic f v) (w : Point) :
    Function.Periodic (D w f) v := by
  intro x
  unfold D
  rw [← fderiv_comp_add_right v,funext per]

theorem state_periodic (u : Development (perturbedProblem ε ξ))
    (per : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) (j : Axis) :
    Function.Periodic (state (representative u q)) ((2*Real.pi) • dy j) := by
  let v := (2*Real.pi) • dy j
  let d := representative u q
  have pΦ : Function.Periodic d.Φ v := per j
  have pU : Function.Periodic d.U v := by
    intro x
    have eq : d.graph (x+v) = d.graph x + v := by
      have hv : PressureRows.label v = 0 := by
        rw [show v = (2*Real.pi) • dy j from rfl,map_smul,PressureRows.label_y,smul_zero]
      rw [Chart.graph,pΦ,map_add,hv,add_zero,add_right_comm]
      rfl
    rw [Chart.U,eq]
    exact physical_periodic u j (d.graph x)
  have pJ : Function.Periodic d.J v := period_D pΦ db
  have pK (k) : Function.Periodic (d.K k) v := period_D pΦ (dy k)
  have pW (k) : Function.Periodic (d.W k) v := period_D pU (dy k)
  intro x
  change state d (x+v) = state d x
  simp only [state,pack,Chart.data,Chart.V,Chart.args,pJ x,pU x,
    period_D pU db x,show ∀ k, d.K k (x+v) = d.K k x from fun k => pK k x,
    show ∀ k, d.W k (x+v) = d.W k x from fun k => pW k x]

theorem pair_periodic (u : Development (perturbedProblem ε ξ))
    (per : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) (j : Axis) :
    Function.Periodic (pair u q) ((2*Real.pi) • dy j) :=
  fun x => Prod.ext (per j x) (state_periodic u per j x)

end Lifted

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

def joint (v : X) := Lifted.lift t₀ (Lifted.pair u (h.trial v.2.1).q) v
def position (v : X) := (h.joint v).1
def field (v : X) := (h.joint v).2

theorem active_germ (started : 0 < t₀) (z : Angles) {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j)
    {s : ℝ} (hs : s ∈ Ico 0 (h.trial z).T) :
    state (Lifted.representative u (h.trial z).q) =ᶠ[𝓝 (atLabel (t₀+s) y)]
      state (h.trial z).q := by
  have data := (h.trial z).data s hs y
  dsimp only at data
  rw [(h.trial z).clock,center_speed phase y (fun _ => rfl),mul_one] at data
  have stamp : Cartesian.time 2 ((h.trial z).q.graph (atLabel (t₀+s) y)) = t₀+s := by
    simp [Chart.graph,atLabel,Cartesian.time,dt,db,Divergence.dx,Cartesian.e]
  exact Lifted.actual_germ data.1 data.2.2.2.2.1
    (by rw [stamp]; exact add_pos_of_pos_of_nonneg started hs.1) data.2.2.2.2.2

theorem joint_read (started : 0 < t₀) (z : Angles) {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j)
    {s : ℝ} (hs : s ∈ Ico 0 (h.trial z).T) :
    h.joint (s,z,y.val 0) = ((h.trial z).q.Φ ((h.trial z).F (atLabel s y)),
      state (h.trial z).q ((h.trial z).F (atLabel s y))) := by
  rw [(h.trial z).clock,center_speed phase y (fun _ => rfl),mul_one]
  have e := Lifted.centered (t₀ := t₀) (Lifted.pair_periodic u (h.periodic z)) phase s
  exact e.trans (Prod.ext rfl (h.active_germ started z phase hs).self_of_nhds)

private theorem charts {z θ : Angles} {y : Icc a b} {s : ℝ}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset θ y j)
    (hs : 0 ≤ s) (live : s < T θ) (late : s < T z * speed κ (h.p z) (θ-z)) :
    (h.trial θ).q.Φ =ᶠ[𝓝 (atLabel (t₀+s) y)] (h.trial z).q.Φ := by
  have unit : speed κ (h.p θ) (offset θ y) = 1 := center_speed phase y (fun _ => rfl)
  have ht : s < (h.sheet θ).T * speed κ (h.p θ) (offset θ y) := by
    rw [h.stop,unit,mul_one]
    exact live
  have hz : s < (h.sheet z).T * speed κ (h.p z) (offset z y) := by
    rw [h.stop,h.rate z phase]
    exact late
  have positive (z) : 0 < speed κ (h.p z) (offset z y) :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (FullCover.torus_rate h.positive h.small (h.supports.size z) _).1
  let p := fun r => atLabel (t₀+r) y
  have hp : Continuous p :=
    ((continuous_const.add continuous_id).smul continuous_const).add continuous_const
  rw [← h.chart θ,← h.chart z]
  have A (r) (hr : r ∈ Icc 0 s) := ((h.sheet θ).ray y).physical (positive θ) hr.1 (hr.2.trans_lt ht)
  have B (r) (hr : r ∈ Icc 0 s) := ((h.sheet z).ray y).physical (positive z) hr.1 (hr.2.trans_lt hz)
  apply chart_overlap_germ hs hp (by rw [(h.sheet θ).row,(h.sheet z).row])
    (by simpa only [p,add_zero] using ((h.sheet θ).initial y).trans ((h.sheet z).initial y).symm)
    (fun r hr => (A r hr).1) (fun r hr => (B r hr).1)
  intro r hr meet
  have right := (B r hr).2.2
  change (h.sheet θ).q.graph (atLabel (t₀+r) y) = (h.sheet z).q.graph (atLabel (t₀+r) y) at meet
  rw [← meet] at right
  exact (A r hr).2.2.trans right.symm

theorem joint_eq (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (z : Angles) {v : X}
    (hv : v ∈ Roof.below T (a 0) (b 0))
    (live : v.1 < T z*speed κ (h.p z) (v.2.1-z)) :
    h.joint v = Lifted.lift t₀ (Lifted.pair u (h.trial z).q) v := by
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up
    (show v.2.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hv.2.2) v.2.1
  have read (w : Angles) := Lifted.centered (t₀ := t₀)
    (Lifted.pair_periodic u (h.periodic w)) phase v.1
  have eq := (read v.2.1).trans ((Lifted.pair_eq u
    (h.charts phase hv.1.le hv.2.1 live) (by rw [(h.trial v.2.1).row,(h.trial z).row])).trans
    (read z).symm)
  rw [lab] at eq
  exact eq

theorem joint_germ (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (g : Continuous T)
    {v : X} (hv : v ∈ Roof.below T (a 0) (b 0)) :
    h.joint =ᶠ[𝓝 v] Lifted.lift t₀ (Lifted.pair u (h.trial v.2.1).q) := by
  have op : IsOpen (Roof.below T (a 0) (b 0)) :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst (g.comp continuous_snd.fst)).inter
        ((Roof.open_slab _ _).preimage continuous_snd))
  have cont : Continuous (fun x : X => T v.2.1*speed κ (h.p v.2.1) (x.2.1-v.2.1)) := by
    simp only [speed,FullCover.rate,FullCover.qCos,FullCover.dot,FullCover.vSin_apply,Pi.sub_apply]
    fun_prop
  have live : v.1 < T v.2.1*speed κ (h.p v.2.1) (v.2.1-v.2.1) := by
    simpa [speed,FullCover.rate,FullCover.qCos,FullCover.dot] using hv.2.1
  filter_upwards [op.mem_nhds hv,(isOpen_lt continuous_fst cont).mem_nhds live] with x hx hX
  exact h.joint_eq lo up _ hx hX

end CenteredPencil

#print axioms Lifted.actual_germ
#print axioms CenteredPencil.joint_read
#print axioms CenteredPencil.joint_germ
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

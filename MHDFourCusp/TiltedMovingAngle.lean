import MHDFourCusp.TiltedMovingCurve
import MHDFourCusp.TiltedContactColumn

/-!
# Moving physical events with the prescribed angular representative

Transport the unrestricted Cartesian derivative between two positive
time germs of one actual solution. The recomposed event is given in
absolute physical time, and its transverse coordinates are exactly
the prescribed point of the lifted torus.
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart db Axis)
open Divergence (dt)
open CartesianEnergy (perturbedProblem)
open Terminal.EntranceCell (physical physical_germ physical_periodic)
open scoped ContDiff

variable {ε t₀ κ : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

theorem shift_derivative {z : Angles} {p : Point}
    (phase : ∀ j : Fin 2, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = p (some j.succ)-z j)
    (mem : p ∈ u.dom) (pos : 0 < Cartesian.time 2 p) :
    let q := event (Cartesian.time 2 p) (Cartesian.longitudinal 2 p) z
    q ∈ u.dom ∧ u.sol q = u.sol p ∧ fderiv ℝ u.sol q = fderiv ℝ u.sol p := by
  intro q
  have member : q ∈ u.dom :=
    Eq.mp (angle_transfer (fun x => x ∈ u.dom)
      (fun j x => propext (u.periodic j x)) phase) mem
  have per (j : Axis) : Function.Periodic (Terminal.EntranceCell.physical u) ((2*Real.pi) • Cartesian.e (some j.succ)) :=
    physical_periodic u j
  have diff (j : Axis) : Function.Periodic (fderiv ℝ (Terminal.EntranceCell.physical u))
      ((2*Real.pi) • Cartesian.e (some j.succ)) := by
    intro y
    rw [← fderiv_comp_add_right,funext (per j)]
  have l := physical_germ u mem pos
  have r := physical_germ u member (by unfold q; rw [FullAtlas.time_event]; exact pos)
  refine ⟨member,?_,?_⟩
  · rw [← l.self_of_nhds,← r.self_of_nhds]
    exact (angle_transfer _ per phase).symm
  · rw [← l.fderiv_eq,← r.fderiv_eq]
    exact (angle_transfer _ diff phase).symm

theorem elapsed (t₀ T : ℝ) :
    Tendsto (fun t => t-t₀) (𝓝[<] (t₀+T)) (𝓝[<] T) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · simpa only [add_sub_cancel_left] using
      ((show Tendsto (fun t : ℝ => t) (𝓝[<] (t₀+T)) (𝓝 (t₀+T)) from
        tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t₀)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change t-t₀ < T
    rw [sub_lt_iff_lt_add,add_comm]
    exact ht

theorem CenteredPencil.angle_event
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (started : 0 < t₀) (z : Angles) {s l : ℝ}
    (hs : s ∈ Ico 0 (T z)) (hl : l ∈ Icc (a 0) (b 0)) :
    let d := h.trial z
    let y := h.center z
    let p := physicalRay d.q d.F (normalLabel y l) s
    let q := event (t₀+s) (normalPosition d.q d.F y s l) z
    p ∈ u.dom ∧ Cartesian.time 2 p = t₀+s ∧
    Cartesian.longitudinal 2 p = normalPosition d.q d.F y s l ∧
    q ∈ u.dom ∧ u.sol q = u.sol p ∧ fderiv ℝ u.sol q = fderiv ℝ u.sol p := by
  intro d y p q
  let a' : Icc a b := ⟨_,normalLabel_mem y hl⟩
  have unit := center_speed (p := h.p z) (κ := κ) (h.phase z) a' (fun j => normalLabel_succ y l j)
  have stamp : d.F (atLabel s (normalLabel y l)) = atLabel (t₀+s) (normalLabel y l) := by
    simpa only [unit,mul_one] using d.clock s a'
  have time : Cartesian.time 2 p = t₀+s := by
    unfold p physicalRay Chart.graph
    rw [stamp]
    simp [atLabel,Cartesian.time,db,Divergence.dx,dt,Cartesian.e]
  have longitude : Cartesian.longitudinal 2 p = normalPosition d.q d.F y s l :=
    d.q.graph_label _
  have mem : p ∈ u.dom := (d.data s ⟨hs.1,hs.2.trans_eq ((h.stop z).symm.trans (h.time z))⟩
    a').2.2.2.2.1
  have phase (j : Fin 2) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = p (some j.succ)-z j := by
    obtain ⟨n,hn⟩ := h.phase z j
    refine ⟨n,hn.trans ?_⟩
    unfold p physicalRay Chart.graph
    rw [stamp]
    simp [offset,atLabel,db,Divergence.dx,dt,Cartesian.e,Pi.single_apply,y]
  have transfer := shift_derivative phase mem (by rw [time]; exact add_pos_of_pos_of_nonneg started hs.1)
  dsimp only at transfer
  rw [time,longitude] at transfer
  exact ⟨mem,time,longitude,transfer⟩

#print axioms shift_derivative
#print axioms CenteredPencil.angle_event
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

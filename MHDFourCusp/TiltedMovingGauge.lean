import MHDFourCusp.TiltedMovingLetters

/-!
# A single pressure offset on all the angled contact charts

The local pressure coordinate in Chart.Valid may carry a different
constant on each germ. Connectedness propagates it along every trial
ray. The common entrance then identifies all these constants, even
when the two angular variables have different period representatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 8150
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullSine (X)
open FullAtlas (event)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Divergence (dt)
open Roof (below)
open scoped ContDiff

variable {ε t₀ κ c k A : ℝ} {q₀ : Chart} {a b : Strip.Point 2}
    {i : Family} {w : Budget} {T : Angles → ℝ} {Y : Angles → Point}

private theorem common_offset {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z]
    {q : Chart} {P : Z → Point} (path : Continuous P)
    (smooth : ∀ z, Smooth q (P z)) :
    ∃ C : ℝ, ∀ z, q.e.ℓ (q.U (P z)) = PressureRows.label (P z)+C := by
  let gauge (z) := q.e.ℓ (q.U (P z))-PressureRows.label (P z)
  have localGauge : IsLocallyConstant gauge := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨d,h⟩ := (smooth z).valid.coordinate
    filter_upwards [(path.tendsto z).eventually h] with v hv
    unfold gauge
    rw [h.self_of_nhds,hv]
    ring
  obtain ⟨C,e⟩ := localGauge.exists_eq_const
  refine ⟨C,?_⟩
  intro z
  have d : q.e.ℓ (q.U (P z))-PressureRows.label (P z) = C := congrFun e z
  linarith only [d]

private theorem level_at (t : ℝ) (x : Strip.Point 2) :
    PressureRows.label (atLabel t x) = x 0 := LowerMatrix.label _ _

section
variable {P : Problem 2 State} {u : Development P} {g : Icc a b → ℝ}

theorem Source.offset (src : Source u q₀ t₀ ε c k A a b) :
    ∃ C : ℝ, ∀ y : Icc a b, q₀.e.ℓ (q₀.U (atLabel t₀ y)) = y.val 0+C := by
  haveI : PreconnectedSpace (Icc a b) :=
    Subtype.preconnectedSpace (convex_Icc (𝕜 := ℝ) a b).isPreconnected
  have path : Continuous (fun y : Icc a b => atLabel t₀ y) :=
    continuous_const.add ((Cartesian.spatial 2).continuous.comp continuous_subtype_val)
  obtain ⟨C,hC⟩ := common_offset path src.smooth
  exact ⟨C,fun y => (hC y).trans (by rw [level_at])⟩

theorem Trial.offset (d : Trial u q₀ t₀ i ε g w) (src : Source u q₀ t₀ ε c k A a b)
    {C : ℝ} (init : ∀ y : Icc a b, q₀.e.ℓ (q₀.U (atLabel t₀ y)) = y.val 0+C)
    {s : ℝ} (hs : s ∈ Ico 0 d.T) (y : Icc a b) :
    q₀.e.ℓ (d.q.U (d.F (atLabel s y))) = y.val 0+C := by
  let I := Ico (0:ℝ) d.T
  haveI : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ico
  let path := fun v : I => d.F (atLabel v y)
  have cont : Continuous path := by
    simp only [path,d.clock]
    unfold atLabel
    fun_prop
  obtain ⟨D,law⟩ := common_offset cont (fun v => (d.data v v.property y).1)
  have along (v : I) : q₀.e.ℓ (d.q.U (path v)) = y.val 0+D := by
    have h := law v
    rw [d.row] at h
    exact h.trans (by unfold path; rw [d.clock,level_at])
  have start := along ⟨0,le_rfl,d.pos⟩
  have meet : d.q.U (d.F (atLabel 0 y)) = q₀.U (atLabel t₀ y) :=
    congrArg Prod.fst (d.source_args y (src.smooth y) (src.field y))
  exact (along ⟨s,hs⟩).trans (start.symm.trans ((congrArg q₀.e.ℓ meet).trans (init y)))

end

namespace CenteredPencil

variable {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

theorem interior_read (started : 0 < t₀) (src : Source u q₀ t₀ ε c k A a b)
    {C : ℝ} (init : ∀ y : Icc a b, q₀.e.ℓ (q₀.U (atLabel t₀ y)) = y.val 0+C)
    {v : X} (hv : v ∈ below T (a 0) (b 0)) :
    let p := event (t₀+v.1) (h.position v) v.2.1
    p ∈ u.dom ∧ u.sol p = (h.field v).1 ∧
    q₀.e.ℓ (u.sol p) = v.2.2+C ∧
    0 < (h.field v).2.1.1 ∧ (symbols q₀.e).RegularAt (h.field v) := by
  intro p
  let z := v.2.1
  let d := h.trial z
  let y := h.center z
  have lab : v.2.2 ∈ Icc (a 0) (b 0) := Ioo_subset_Icc_self hv.2.2
  let l : Icc a b := ⟨_,normalLabel_mem y lab⟩
  have phase (j : Fin 2) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z l j := h.phase z j
  have hs : v.1 ∈ Ico 0 d.T := ⟨hv.1.le,hv.2.1.trans_eq ((h.stop z).symm.trans (h.time z))⟩
  have read := h.joint_read started z phase hs
  have pos : h.position v = d.q.Φ (d.F (atLabel v.1 l)) := congrArg Prod.fst read
  have fld : h.field v = state d.q (d.F (atLabel v.1 l)) := congrArg Prod.snd read
  have member := (h.angle_event started z ⟨hv.1.le,hv.2.1⟩ lab).2.2.2
  have eq : p = event (t₀+v.1) (normalPosition d.q d.F y v.1 v.2.2) z := by
    unfold p
    rw [pos]
    rfl
  have smooth := (d.data _ hs l).1
  have value : u.sol p = d.q.U (d.F (atLabel v.1 l)) := by
    rw [eq]
    exact member.2.1.trans (d.data _ hs l).2.2.2.2.2.self_of_nhds.symm
  rw [fld]
  refine ⟨?_,value,?_,smooth.valid.positive,?_⟩
  · rw [eq]; exact member.1
  · rw [value]; exact d.offset src init hs l
  · rw [← d.row]
    exact smooth.regular

end CenteredPencil

#print axioms Source.offset
#print axioms Trial.offset
#print axioms CenteredPencil.interior_read
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

import MHDFourCusp.TiltedChartJetBound
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Lifting the old physical entrance from a single transverse cell

A common integral displacement transports the chart, the field, and
the germ of the equation.  For a development the solution itself only
has to be periodic on its domain.  We transport the interior of the
agreement set, rather than any extension of the solution off the domain.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart Axis db dy label)
open scoped ContDiff
local notation "S" => Strip.Point 2
local notation "τ" => (2*Real.pi)

variable {q : Chart} {s R : ℝ} {O : Set Point}

/-- The displacement is chosen once for all fields and predicates. -/
theorem fundamental_shift (z : S) :
    ∃ v : S, v 0 = 0 ∧ (∀ j : Fin 2, (z+v) j.succ ∈ Icc 0 τ) ∧
      ∀ {E : Type} (f : Point → E), (∀ j : Axis, Function.Periodic f (τ • dy j)) →
        Function.Periodic f (Cartesian.spatial 2 v) := by
  let n (j : Fin 2) := -toIcoDiv Real.two_pi_pos 0 (z j.succ)
  let b (j : Fin 2) := n j • (τ • (Pi.single j.succ 1 : S))
  refine ⟨b 0+b 1,by simp [b,Pi.single_apply],?_,?_⟩
  · intro j
    have hv : (b 0+b 1) j.succ = n j • τ := by
      simp only [Pi.add_apply,b,Pi.smul_apply,Pi.single_apply,Fin.succ_inj]
      revert j
      rw [Fin.forall_fin_two]
      constructor <;> norm_num
    have h := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 (z j.succ)
    rw [zero_add] at h
    rw [Pi.add_apply,hv]
    simpa only [n,neg_smul,← sub_eq_add_neg] using (Ico_subset_Icc_self h)
  · intro E f per
    have shift (j : Axis) : Cartesian.spatial 2 (b j) = n j • (τ • dy j) := by
      unfold b
      rw [map_zsmul,map_smul,Cartesian.spatial_single]
      rfl
    rw [map_add,shift,shift]
    exact ((per 0).zsmul _).add_period ((per 1).zsmul _)

theorem shift_graph {v : Point} (per : Function.Periodic q.Φ v)
    (hv : label v = 0) (x : Point) : q.graph (x+v) = q.graph x + v := by
  simp only [Chart.graph,per x,map_add,hv,add_zero]
  rw [add_right_comm]

theorem label_translate (s : ℝ) (y v : S) :
    atLabel s (y+v) = atLabel s y + Cartesian.spatial 2 v := by
  rw [atLabel,map_add,← add_assoc]
  rfl

theorem periodic_smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x v : E} {f : E → F}
    (per : Function.Periodic f v) (h : ContDiffAt ℝ ∞ f (x+v)) :
    ContDiffAt ℝ ∞ f x := by
  have hc := h.comp x (f := fun z => z+v) (contDiffAt_id.add contDiffAt_const)
  change ContDiffAt ℝ ∞ (fun z => f (z+v)) x at hc
  rwa [funext per] at hc

/-- An ambient periodic set can be the old patch or the domain of the
physical development.  No positivity of the time is needed here. -/
theorem incoming_lift
    (perΦ : ∀ j : Axis, Function.Periodic q.Φ (τ • dy j))
    (perU : ∀ j : Axis, Function.Periodic q.u (τ • dy j))
    (perO : ∀ (j : Axis) (p : Point), p + τ • dy j ∈ O ↔ p ∈ O)
    (core : ∀ z : S, |z 0| < R → (∀ j : Fin 2, z j.succ ∈ Icc 0 τ) →
      q.graph (atLabel s z) ∈ O ∧ Smooth q (atLabel s z)) :
    ∀ z : S, |z 0| < R →
      let p := q.graph (atLabel s z)
      p ∈ O ∧ ContDiffAt ℝ ∞ q.u p ∧ ∀ᶠ w in 𝓝 p, Divergence.SolvesAt q.u w := by
  intro z hz
  obtain ⟨v,hv,cell,move⟩ := fundamental_shift z
  obtain ⟨mem,sm⟩ := core (z+v) (by simpa only [Pi.add_apply,hv,add_zero]) cell
  have ambient := sm.physical
  have solves := sm.valid.physical
  have eq : q.graph (atLabel s (z+v)) = q.graph (atLabel s z)+Cartesian.spatial 2 v := by
    rw [label_translate,shift_graph (move q.Φ perΦ) hv]
  rw [eq] at mem ambient solves
  have inSet := move (fun p : Point => p ∈ O) (fun j p => propext (perO j p))
  have period := move q.u perU
  refine ⟨(iff_of_eq (inSet _)).mp mem,periodic_smooth period ambient,?_⟩
  have path : Tendsto (fun p => p+Cartesian.spatial 2 v) (𝓝 (q.graph (atLabel s z)))
      (𝓝 (q.graph (atLabel s z)+Cartesian.spatial 2 v)) :=
    (continuous_id.add continuous_const).continuousAt
  filter_upwards [path.eventually solves] with p hp
  have der : fderiv ℝ q.u (p+Cartesian.spatial 2 v) = fderiv ℝ q.u p := by
    rw [← fderiv_comp_add_right,funext period]
  have space : Divergence.spatial q.u (p+Cartesian.spatial 2 v) = Divergence.spatial q.u p := by
    funext k
    rw [Divergence.spatial,der]
    rfl
  simpa only [Divergence.SolvesAt,space,period p,der] using hp

private theorem shifted_interior {A : Set Point} {v : Point}
    (h : ∀ p : Point, p+v ∈ A ↔ p ∈ A) (x : Point) :
    x+v ∈ _root_.interior A ↔ x ∈ _root_.interior A := by
  rw [mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds,← Filter.eventually_mem_set,
    ← Filter.eventually_mem_set]
  constructor
  · intro hx
    have path : Tendsto (fun p => p+v) (𝓝 x) (𝓝 (x+v)) :=
      (continuous_id.add continuous_const).continuousAt
    filter_upwards [path.eventually hx] with p hp using (h p).mp hp
  · intro hx
    have path : Tendsto (fun p => p-v) (𝓝 (x+v)) (𝓝 x) := by
      simpa only [add_sub_cancel_right] using
        (show Tendsto (fun p => p-v) (𝓝 (x+v)) (𝓝 (x+v-v)) from
          (continuous_id.sub continuous_const).continuousAt)
    filter_upwards [path.eventually hx] with p hp
    simpa only [sub_add_cancel] using (h (p-v)).mpr hp

/-- On a positive-time section, open agreement on the fundamental
cell gives the entrance and the same physical germ at every lift. -/
theorem incoming_development {P : Problem 2 State} (u : Development P)
    (hs : 0 < s) (period : ∀ j, P.period j = τ)
    (perΦ : ∀ j : Axis, Function.Periodic q.Φ (τ • dy j))
    (perU : ∀ j : Axis, Function.Periodic q.u (τ • dy j))
    (core : ∀ z : S, |z 0| < R → (∀ j : Fin 2, z j.succ ∈ Icc 0 τ) →
      let p := q.graph (atLabel s z)
      p ∈ u.dom ∧ Smooth q (atLabel s z) ∧ q.u =ᶠ[𝓝 p] u.sol) :
    (∀ z : S, |z 0| < R →
      let p := q.graph (atLabel s z)
      p ∈ u.dom ∧ ContDiffAt ℝ ∞ q.u p ∧ ∀ᶠ w in 𝓝 p, Divergence.SolvesAt q.u w) ∧
    (∀ z : S, |z 0| < R → q.u =ᶠ[𝓝 (q.graph (atLabel s z))] u.sol) := by
  let A : Set Point := {p | p ∈ u.dom ∧ q.u p = u.sol p}
  have perA (j : Axis) (p : Point) : p+τ • dy j ∈ A ↔ p ∈ A := by
    have dom : p+τ • dy j ∈ u.dom ↔ p ∈ u.dom := by
      simpa only [period] using u.periodic j p
    change (_ ∈ u.dom ∧ _ = _) ↔ (_ ∈ u.dom ∧ _ = _)
    rw [dom,perU j p]
    by_cases hp : p ∈ u.dom
    · have shift : u.sol (p+τ • dy j) = u.sol p := by
        simpa only [period] using u.shift j p hp
      rw [shift]
    · simp [hp]
  have inside (z : S) (hz : |z 0| < R) (cell : ∀ j : Fin 2, z j.succ ∈ Icc 0 τ) :
      q.graph (atLabel s z) ∈ _root_.interior A ∧ Smooth q (atLabel s z) := by
    obtain ⟨mem,sm,field⟩ := core z hz cell
    have time : 0 < Cartesian.time 2 (q.graph (atLabel s z)) := by
      simpa [Chart.graph,atLabel,db,Divergence.dt,Divergence.dx,Cartesian.e,
        Cartesian.time,Pi.single_apply] using hs
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_,sm⟩
    filter_upwards [u.nhds_of_pos mem time,field] with y hy eq using ⟨hy,eq⟩
  have all := incoming_lift perΦ perU (fun j => shifted_interior (perA j)) inside
  constructor
  · intro z hz
    obtain ⟨mem,sm,eq⟩ := all z hz
    exact ⟨(interior_subset mem).1,sm,eq⟩
  · intro z hz
    filter_upwards [mem_interior_iff_mem_nhds.mp (all z hz).1] with y hy using hy.2

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.incoming_lift
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.incoming_development

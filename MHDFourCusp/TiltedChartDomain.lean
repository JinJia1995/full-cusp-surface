import MHDFourCusp.TiltedChartCubic
import FullCuspBoundary

/-!
# Every zero of the tilted spacing is a physical boundary point

The graph position at the limiting label is built from the left trace,
not by evaluating the pressure inverse at the singular time. The value
and the Cartesian derivative on the approaching graph are those of the
same development. A finite derivative at the limiting point would
contradict the blow-up of its fixed pressure projection.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development world_nhds)
open PressureRows (Chart D db dy Axis label)
open Divergence (dt)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P}
  {a b : Strip.Point 2} {q : Chart} {F : Point → Point} {T : ℝ} {G : Icc a b → ℝ}

def physicalRay (q : Chart) (F : Point → Point) (y : Strip.Point 2) (s : ℝ) :=
  q.graph (F (atLabel s y))

def limitPoint (F : Point → Point) (T : ℝ) (X : Icc a b → ℝ) (y : Icc a b) : Point :=
  F (atLabel T y) + (X y - label (F (atLabel T y))) • db

/-- All labels have a physical state limit. Exclusion from the domain
is asserted only for the zeros of G, not for the entire terminal cut. -/
structure DomainTrace (u : Development P) (q : Chart) (F : Point → Point)
    (T : ℝ) (G : Icc a b → ℝ) (X : Icc a b → ℝ) (Z : Icc a b → Q)
    (R : Icc a b → State) (A : Icc a b → ℝ) : Prop where
  continuous : Continuous X ∧ Continuous Z ∧ Continuous R ∧ Continuous A
  spacing : ∀ y, (Z y).2.1.1 = G y
  zero : ∃ y, G y = 0
  inside : ∀ s ∈ Ico 0 T, ∀ y : Icc a b, let p := physicalRay q F y s
    p ∈ u.dom ∧ q.u =ᶠ[𝓝 p] u.sol ∧ u.sol p = q.U (F (atLabel s y)) ∧
      D db u.sol p = D db q.u p
  position : TendstoUniformly (fun s (y : Icc a b) => q.Φ (F (atLabel s y))) X (𝓝[<] T)
  packed : TendstoUniformly (fun s (y : Icc a b) => state q (F (atLabel s y))) Z (𝓝[<] T)
  stateLimit : ∀ y : Icc a b, Tendsto (fun s => u.sol (physicalRay q F y s)) (𝓝[<] T) (𝓝 (Z y).1)
  graphLimit : ∀ y : Icc a b, Tendsto (physicalRay q F y) (𝓝[<] T) (𝓝 (limitPoint F T X y))
  closure : ∀ y, limitPoint F T X y ∈ closure u.dom
  contact : ∀ y, G y = 0 →
    CubicAt X (fun z => (Z z).1) R A q.e.ℓ y ∧
    R y = q.e.vector ((Z y).1,(Z y).2.1.2) ∧
    Tendsto (fun s => q.J (F (atLabel s y)) • D db u.sol (physicalRay q F y s))
      (𝓝[<] T) (𝓝 (R y)) ∧
    Tendsto (fun s => q.e.ℓ (D db u.sol (physicalRay q F y s))) (𝓝[<] T) atTop ∧
    limitPoint F T X y ∈ frontier u.dom ∧ limitPoint F T X y ∉ u.dom

def CauchyCusp (u : Development P) (q : Chart) (F : Point → Point)
    (T : ℝ) (G : Icc a b → ℝ) : Prop :=
  ∃ X Z R A, DomainTrace u q F T G X Z R A

/-- Use a given zero without choosing any other contact label. -/
theorem CauchyCusp.at_zero (h : CauchyCusp u q F T G) {y : Icc a b} (hy : G y = 0) :
    ∃ p : Point, Tendsto (physicalRay q F y) (𝓝[<] T) (𝓝 p) ∧
      p ∈ frontier u.dom ∧ p ∉ u.dom ∧
      Tendsto (fun s => q.e.ℓ (D db u.sol (physicalRay q F y s))) (𝓝[<] T) atTop ∧
      Tendsto (fun s => ‖D db u.sol (physicalRay q F y s)‖) (𝓝[<] T) atTop := by
  obtain ⟨X,Z,R,A,d⟩ := h
  obtain ⟨_,_,_,blow,boundary,outside⟩ := d.contact y hy
  refine ⟨_,d.graphLimit y,boundary,outside,blow,tendsto_atTop.2 ?_⟩
  intro M
  filter_upwards [blow.eventually (eventually_gt_atTop (‖q.e.ℓ‖ * M))] with s hs
  let v := D db u.sol (physicalRay q F y s)
  have bound : q.e.ℓ v ≤ ‖q.e.ℓ‖ * ‖v‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (q.e.ℓ.le_opNorm v))
  exact (lt_of_mul_lt_mul_left (hs.trans_le bound) (norm_nonneg _)).le

private theorem projected_excludes {p : Point} {γ : ℝ → Point} {ℓ : State →L[ℝ] ℝ}
    (ht : 0 < Cartesian.time 2 p) (hl : Tendsto γ (𝓝[<] T) (𝓝 p))
    (hb : Tendsto (fun s => ℓ (D db u.sol (γ s))) (𝓝[<] T) atTop) :
    p ∉ u.dom := by
  intro hp
  have reg := (u.smooth p hp).contDiffAt (world_nhds ht)
  have con := (reg.fderiv_right (m := 0) (by simp)).continuousAt
  have lim := ℓ.continuous.continuousAt.tendsto.comp ((con.tendsto.comp hl).eval_const db)
  exact not_tendsto_atTop_of_tendsto_nhds lim hb

theorem PhysicalCusp.on_domain (hc : PhysicalCusp q F T G) (hT : 0 < T)
    (path : ∀ y : Icc a b, Continuous (fun s => F (atLabel s y)))
    (positive : ∀ y : Icc a b, 0 < Cartesian.time 2 (F (atLabel T y)))
    (actual : ∀ s ∈ Ico 0 T, ∀ y : Icc a b, let p := physicalRay q F y s
      p ∈ u.dom ∧ q.u =ᶠ[𝓝 p] u.sol) :
    CauchyCusp u q F T G := by
  obtain ⟨X,Z,R,A,cX,cZ,cR,cA,hX,hZ,_,_,hz,hzero,contact⟩ := hc
  have limit (y : Icc a b) :
      Tendsto (physicalRay q F y) (𝓝[<] T) (𝓝 (limitPoint F T X y)) := by
    have hp : Tendsto (fun s => F (atLabel s y)) (𝓝[<] T) (𝓝 (F (atLabel T y))) :=
      (path y).continuousAt.continuousWithinAt
    exact hp.add (((hX.tendsto_at y).sub
      (label.continuous.continuousAt.tendsto.comp hp)).smul tendsto_const_nhds)
  have cl (y : Icc a b) : limitPoint F T X y ∈ closure u.dom :=
    mem_closure_of_tendsto (limit y)
      (eventually_of_mem (Ico_mem_nhdsLT hT) fun s hs => (actual s hs y).1)
  have equal (s : ℝ) (hs : s ∈ Ico 0 T) (y : Icc a b) :
      D db q.u (physicalRay q F y s) = D db u.sol (physicalRay q F y s) :=
    congrArg (fun L : Point →L[ℝ] State => L db) ((actual s hs y).2.fderiv_eq (𝕜 := ℝ))
  refine ⟨X,Z,R,A,⟨⟨cX,cZ,cR,cA⟩,hz,hzero,?_,hX,hZ,?_,limit,cl,?_⟩⟩
  · intro s hs y
    obtain ⟨hi,hg⟩ := actual s hs y
    exact ⟨hi,hg,hg.self_of_nhds.symm,(equal s hs y).symm⟩
  · intro y
    refine (hZ.tendsto_at y).fst_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with s hs
    exact (actual s hs y).2.self_of_nhds
  · intro y hy
    obtain ⟨cubic,vec,res,blow⟩ := contact y hy
    have high : Tendsto (fun s => q.e.ℓ (D db u.sol (physicalRay q F y s))) (𝓝[<] T) atTop := by
      refine blow.congr' ?_
      filter_upwards [Ico_mem_nhdsLT hT] with s hs
      exact congrArg q.e.ℓ (equal s hs y)
    have ht : 0 < Cartesian.time 2 (limitPoint F T X y) := by
      have hdb : Cartesian.time 2 db = 0 := by simp [Cartesian.time,db,Divergence.dx,Cartesian.e]
      rw [limitPoint,map_add,map_smul,hdb,smul_zero,add_zero]
      exact positive y
    have outside := projected_excludes ht (limit y) high
    refine ⟨cubic,vec,?_,high,⟨cl y,fun h => outside (interior_subset h)⟩,outside⟩
    refine res.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with s hs
    exact congrArg (fun v : State => q.J (F (atLabel s y)) • v) (equal s hs y)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.PhysicalCusp.on_domain
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CauchyCusp.at_zero

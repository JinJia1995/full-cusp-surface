import MHDFourCusp.GeneralEntranceInputs
import MHDFourCusp.TiltedRestart27Prefix

/-!
# Sampling one development and extending its field periodically away from the domain
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryAttach) "Σ₁" => Sample c i B J N k n

open FullBoundary (Development)
open PressureRows (Eigen)
open Comparison (Cylinder)
open Cartesian (time)
open MHDFourCusp.Cauchy (shift)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}

structure Attached (s : Σ₁) (v : Development (Cauchy.problem S g)) : Prop where
  field : s.V = v.sol
  physical : Slab.Physical v
  inside : Cylinder c.W s.ε s.t s.x ⊆ v.dom

variable {β ε w r ρ t a x : ℝ} {d : Localization.Profile} {R : ℝ → ℝ}
    {U : Profile} {z : State}

def anchor (h : Access c i β ε w r ρ B J t a x d R U z v N k n)
    (sm : ∀ y ∈ Cylinder c.W ε t x, ContDiffAt ℝ ∞ v.sol y) : Σ₁ :=
  ⟨β,ε,w,r,ρ,t,a,x,d,R,U,z,v.sol,h.ready,h.accurate,sm,t-ε^50,0,0,h.ready.entry,
    by rw [abs_zero]; exact half_pos h.ready.width.1⟩

theorem anchor_attached (h : Access c i β ε w r ρ B J t a x d R U z v N k n)
    (sm : ∀ y ∈ Cylinder c.W ε t x, ContDiffAt ℝ ∞ v.sol y) :
    (anchor h sm).Attached v := ⟨rfl,h.physical,h.inside⟩

def atPoint (s : Σ₁) {u l : ℝ} (ht : u ∈ outerTimes s.t s.ε s.r)
    (hl : |l| < s.ρ/2) (θ : FullCover.Angles) : Σ₁ :=
  {s with u := u, time := ht, l := l, label := hl, θ := θ}

theorem Attached.atPoint {s : Σ₁} (h : s.Attached v) {u l : ℝ}
    (ht : u ∈ outerTimes s.t s.ε s.r) (hl : |l| < s.ρ/2) (θ : FullCover.Angles) :
    (s.atPoint ht hl θ).Attached v := ⟨h.field,h.physical,h.inside⟩

def world (v : Development (Cauchy.problem S g)) (z : Point) : State := by
  classical exact if z ∈ v.dom then v.sol z else rest

theorem world_germ (v : Development (Cauchy.problem S g)) {y : Point}
    (hy : y ∈ v.dom) (ht : 0 < Cartesian.time 2 y) : world v =ᶠ[𝓝 y] v.sol := by
  filter_upwards [v.nhds_of_pos hy ht] with z hz
  simp only [world,if_pos hz]

theorem world_periodic (v : Development (Cauchy.problem S g)) (j : Fin 2) (z : Point) :
    world v (shift j z) = world v z := by
  have hp : shift j z ∈ v.dom ↔ z ∈ v.dom := v.periodic j z
  by_cases h : z ∈ v.dom
  · simp only [world,if_pos (hp.mpr h),if_pos h]
    exact v.shift j z h
  simp only [world,if_neg (mt hp.mp h),if_neg h]

theorem Attached.repeats {s : Σ₁} (h : s.Attached v) : Repeats s.V c.W s.ε s.t s.x := by
  rw [h.field]
  exact fun j y hy => v.shift j y (h.inside hy)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.anchor_attached
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Attached.atPoint
#print axioms MHDFourCusp.MHD.General.Entry.Sample.world_germ
#print axioms MHDFourCusp.MHD.General.Entry.Sample.world_periodic
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Attached.repeats

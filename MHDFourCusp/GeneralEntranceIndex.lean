import MHDFourCusp.GeneralEntranceSites

/-!
# One higher energy index for all local choices of all four families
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
local notation (name := entryIndex) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen Chart Axis dy)
open PressureEnergy (Box Space)
open PressureWord.Top (Cell)
open PressureWord.Top.Joint
open PressureWord.Top.Joint.Fiber (uniformClockCost torusPencil)
open PressureWord.Top.Joint.EntryEnergy (charge)
open PressureWord.Top.Joint.Cut (PaidAtWidth)
open FullBoundary (Development Greatest)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {e : Eigen} {u : State} {r δ ε η a κ τ P : ℝ}

structure Atlas (c : PlaneBounds) (B J P : ℝ) where
  pos : 0 < P
  sites : ∀ i, Finset (Site c i B J P)
  cover : ∀ i, ∀ b : fields, ∃ v ∈ sites i, b ∈ v.patch

theorem atlas_exists (c : PlaneBounds) (hB : 0 < B) (hJ : 1 < J) :
    ∃ P : ℝ, Nonempty (Atlas c B J P) := by
  obtain ⟨P,hP,s,cover⟩ := finite_sites c hB hJ
  exact ⟨P,⟨⟨hP,s,cover⟩⟩⟩

def Atlas.index (t : Atlas c B J P) :=
  Finset.univ.sup (fun i => (t.sites i).sup Site.n)

theorem Atlas.below (t : Atlas c B J P) (v : Site c i B J P) (h : v ∈ t.sites i) :
    v.n ≤ t.index := by
  exact (Finset.le_sup h (f := Site.n)).trans
    (Finset.le_sup (Finset.mem_univ i) (f := fun j => (t.sites j).sup Site.n))

structure Levels (t : Atlas c B J P) (m N : ℕ) : Prop where
  order : 32 ≤ N
  bound : t.index ≤ N
  inner : 23 ≤ m
  nested : m ≤ N
  room : Higher.level N m*m ≤ 1/10

theorem Atlas.levels (t : Atlas c B J P) {m : ℕ} (hm : 23 ≤ m) :
    ∃ N : ℕ, Levels t m N := by
  obtain ⟨N,h,hmN,small⟩ := Higher.level_choice (show 0 < m by omega) (max 32 t.index)
  exact ⟨N,le_trans (le_max_left _ _) h,le_trans (le_max_right _ _) h,hm,hmN,small⟩

theorem Atlas.eventually_all_sites (t : Atlas c B J P) {X : Type*} {l : Filter X}
    {W : ∀ i, Site c i B J P → X → Prop}
    (h : ∀ i, ∀ v ∈ t.sites i, ∀ᶠ x in l, W i v x) :
    ∀ᶠ x in l, ∀ i, ∀ v ∈ t.sites i, W i v x := by
  apply eventually_all.mpr
  intro i
  exact (eventually_all_finite (t.sites i).finite_toSet).mpr (h i)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.atlas_exists
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Atlas.below
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Atlas.levels
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Atlas.eventually_all_sites

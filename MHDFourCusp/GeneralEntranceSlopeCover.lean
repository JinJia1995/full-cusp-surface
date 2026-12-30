import MHDFourCusp.GeneralEntranceSetup

/-!
# One slope budget on the four families and the entire background interval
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
local notation (name := entrySlopeCover) "Σ₁" => Sample c i B J N k n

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

theorem finite_real_upper {Y : Type*} (s : Finset Y) (f : Y → ℝ) :
    ∃ L > (0:ℝ), ∀ y ∈ s, f y ≤ L := by
  obtain ⟨l,hl⟩ := (s.finite_toSet.image f).bddAbove
  exact ⟨max 1 l,zero_lt_one.trans_le (le_max_left _ _),
    fun y hy => (hl (mem_image_of_mem f hy)).trans (le_max_right _ _)⟩

def HasSlope (c : PlaneBounds) (B J : ℝ) (hκ : 0 < κ) (i : Family) (P : ℝ) : Prop :=
  ∀ b : fields, ∃ (e : Eigen) (u : State) (r : ℝ) (p : Prices),
    Lens i e u r ∧ dist (background b) u < r/4 ∧ Supply c i B J e u r p ∧
    (p.cover i hκ).threshold i ≤ P

theorem slope_family (c : PlaneBounds) (hB : 0 < B) (hJ : 1 < J) (hκ : 0 < κ) (i : Family) :
    ∃ P > (0:ℝ), HasSlope c B J hκ i P := by
  choose e r lens using fun b : fields => lens_at i (background_oblique b.property)
  choose p supply using fun b : fields => (lens b).toWindow.supply c hB hJ
  let U := fun v : fields => {b : fields | dist (background b) (background v) < r v/4}
  have op (v) : IsOpen (U v) := by
    have h : Continuous (fun b : fields => background b) :=
      background_smooth.continuous.comp continuous_subtype_val
    exact isOpen_lt (h.dist continuous_const) continuous_const
  have inside (v) : v ∈ U v := by
    change dist (background v) (background v) < r v/4
    rw [dist_self]
    exact div_pos (lens v).pos (by norm_num)
  obtain ⟨s,cover⟩ := finite_backgrounds op inside
  obtain ⟨P,hP,high⟩ := finite_real_upper s (fun v => ((p v).cover i hκ).threshold i)
  refine ⟨P,hP,?_⟩
  intro b
  obtain ⟨v,hv,hb⟩ := cover b
  exact ⟨e v,background v,r v,p v,lens v,hb,supply v,high v hv⟩

theorem common_slope (c : PlaneBounds) (hB : 0 < B) (hJ : 1 < J) :
    ∃ P > (0:ℝ), ∀ i, HasSlope c B J (reserve_pos B hJ) i P := by
  choose L _hL bound using slope_family c hB hJ (reserve_pos B hJ)
  obtain ⟨P,hP,high⟩ := finite_real_upper Finset.univ L
  refine ⟨P,hP,fun i b => ?_⟩
  obtain ⟨e,u,r,p,lens,hb,supply,low⟩ := bound i b
  exact ⟨e,u,r,p,lens,hb,supply,low.trans (high i (Finset.mem_univ i))⟩

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.finite_real_upper
#print axioms MHDFourCusp.MHD.General.Entry.Sample.slope_family
#print axioms MHDFourCusp.MHD.General.Entry.Sample.common_slope

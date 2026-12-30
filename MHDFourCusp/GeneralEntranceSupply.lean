import MHDFourCusp.GeneralEntrancePhysicalCosts

/-!
# Order thirteen controls the constants before choosing a higher energy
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
local notation (name := entrySupply) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen Chart)
open PressureEnergy (Box Space)
open PressureWord.Top (Cell)
open PressureWord.Top.Joint.Cut (FieldTrace)
open PressureWord.Top.Joint.Fiber (EntryWords)
open PressureWord.Top.Joint.EntryEnergy (FieldFace rateCost shift_ready shift_trace match_curvature)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open PressureWord.Hierarchy (curvature)
open FullBoundary (Development)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {e : Eigen} {u : State} {r δ ε η a κ τ : ℝ}

def Supply (c : PlaneBounds) (i : Family) (B J : ℝ) (e : Eigen) (u : State)
    (r : ℝ) (p : Prices) : Prop :=
  ∀ a > (0:ℝ), ∀ τ : ℝ, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ hd : 0 < δ,
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J 13 14 717, s.ε = ε →
    dist (background s.b) u ≤ r/4 → δ < s.ρ/2 → ∀ η ∈ Icc ε (τ*ε),
      Initial p i u (s.face hd) (s.chart e) (reserve B J) δ ε η r a

theorem Window.supply (w : Window i e u r) (c : PlaneBounds) (hB : 0 < B) (hJ : 1 < J) :
    ∃ p : Prices, Supply c i B J e u r p := by
  have hk : 4 ≤ (14 : ℕ) := by decide
  have hN : 3 ≤ (13 : ℕ) := by decide
  have hn : 105 ≤ (717 : ℕ) := by decide
  obtain ⟨K,hK,_,_,fac⟩ := w.faces c hB hJ hk hN hn
  obtain ⟨D,hD,R,stat⟩ := w.static c hB hJ hk hN hn
  obtain ⟨C,hC,acc⟩ := accurate_face c i hB hJ (show 2 ≤ 14 by decide)
    (show 1 ≤ 13 by decide) (show 3 ≤ 717 by decide)
  obtain ⟨Z,hZ,ang⟩ := angular_face c i B hJ hk hN (show 55 ≤ 717 by decide)
  obtain ⟨V,hV,two⟩ := w.face_jets c B (j := 2) (N := 13) (k := 14) (n := 717)
    hJ (by decide) (by decide) (by decide) (by decide)
  obtain ⟨L,hL,init⟩ := w.face_jets c B (j := 13) (N := 13) (k := 14) (n := 717)
    hJ (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨D,R,K,C,V,L,Z,hD,hK,hC,hV,hL,hZ⟩,?_⟩
  intro a ha τ
  filter_upwards [fac] with δ face
  obtain ⟨hd,face⟩ := face
  refine ⟨hd,?_⟩
  have small : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ 1 ∧ η^4 ≤ r/8 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,Ioc_mem_nhdsGT
      (div_pos w.pos (by norm_num : (0:ℝ)<8))] with η h v
    exact ⟨h.2,(pow_le_of_le_one h.1.le h.2 (by decide : 4 ≠ 0)).trans v.2⟩
  filter_upwards [face,stat a ha,acc,ang,two,init,across_units small τ]
    with ε face stat acc ang two init small
  rintro s rfl hb hr η hη
  have hb' : dist (background s.b) u ≤ r/2 := hb.trans (by linarith only [w.pos])
  have b := face s rfl hb' hr
  have v := two s rfl hb' hd hr η hη.1
  have l := init s rfl hb' hd hr η hη.1
  obtain ⟨ordinary,osc⟩ := ang s rfl e hd hr
  obtain ⟨one,four⟩ := small η (s.pos.trans_le hη.1) hη.2
  refine ⟨b.ready,shift_trace s.pos hη.1 b.trace v,b.curve,acc s rfl e hd hr,ordinary,
    ⟨?_,b.ready.upper,?_,v,l,l⟩⟩
  · intro z hz
    rw [s.face_target hd hr z hz]
    exact stat (s.onFace hd hr z hz) rfl hb η hη.1 one four
  · intro y z h
    refine (osc y z h).trans ?_
    rw [one_mul]
    exact (pow_le_pow_of_le_one s.pos.le s.unit (by decide : 5 ≤ 52)).trans
      (pow_le_pow_left₀ s.pos.le hη.1 5)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Window.supply

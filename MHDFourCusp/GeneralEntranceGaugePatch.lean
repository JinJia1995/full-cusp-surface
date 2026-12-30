import MHDFourCusp.GeneralEntranceOrders

/-!
# Constant spectral branches on neighborhoods in the whole background segment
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
local notation (name := entryGaugePatch) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen)
variable {τ : ℝ}

def nearby (i : Family) (u : State) (r d τ : ℝ) : Set fields :=
  {b | dist (background b) u < r/4 ∧ gauge i b/d ∈ Ioo 1 τ}

theorem nearby_open (i : Family) (u : State) (r d τ : ℝ) : IsOpen (nearby i u r d τ) := by
  have bg : Continuous (fun b : fields => background b) :=
    background_smooth.continuous.comp continuous_subtype_val
  have w : Continuous (fun b : fields => gauge i b) :=
    continuous_const.div (genuine_continuous (fun b : fields => b.property)
      continuous_subtype_val i) (fun b => genuine_ne i (background_oblique b.property))
  exact (isOpen_lt (bg.dist continuous_const) continuous_const).inter
    (isOpen_Ioo.preimage (w.div_const d))

theorem choose_unit (i : Family) (b : fields) {r : ℝ} (hr : 0 < r) (ht : 1 < τ) :
    ∃ d : ℝ, d ≠ 0 ∧ b ∈ nearby i (background b) r d τ := by
  obtain ⟨v,hv,hv'⟩ := exists_between ht
  have h := gauge_ne i b.property
  have hn := zero_lt_one.trans hv
  refine ⟨gauge i b / v,div_ne_zero h hn.ne',?_,?_⟩
  · rw [dist_self]; positivity
  · rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ h]
    exact ⟨hv,hv'⟩

theorem scaled_twice (e : Eigen) (a b : ℝ) : (e.scaled a).scaled b = e.scaled (b*a) := by
  simp only [PressureRows.Eigen.scaled,smul_smul,mul_inv]

theorem change_unit (s : Σ₁) (e : Eigen) {d : ℝ} (hd : d ≠ 0) :
    (s.chart e).e = (e.scaled d).scaled (gauge i s.b/d*s.ε) := by
  rw [scaled_twice,show gauge i s.b/d*s.ε*d = s.ε*gauge i s.b by field_simp; ring]
  rfl

theorem nearby_scale (s : Σ₁) {u : State} {r d τ : ℝ}
    (h : (⟨s.b,s.ready.inlet.hb⟩ : fields) ∈ nearby i u r d τ) :
    dist (background s.b) u ≤ r/4 ∧ gauge i s.b/d*s.ε ∈ Icc s.ε (τ*s.ε) := by
  have v : gauge i s.b/d ∈ Ioo 1 τ := h.2
  exact ⟨h.1.le,le_mul_of_one_le_left s.pos.le v.1.le,
    mul_le_mul_of_nonneg_right v.2.le s.pos.le⟩

theorem finite_backgrounds {U : fields → Set fields} (op : ∀ b, IsOpen (U b))
    (self : ∀ b, b ∈ U b) :
    ∃ t : Finset fields, ∀ b : fields, ∃ v ∈ t, b ∈ U v := by
  letI : CompactSpace fields := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨t,cover⟩ := isCompact_univ.elim_finite_subcover U op
    (fun b _ => mem_iUnion.mpr ⟨b,self b⟩)
  refine ⟨t,fun b => ?_⟩
  obtain ⟨v,hv,w⟩ := mem_iUnion₂.mp (cover (mem_univ b))
  exact ⟨v,hv,w⟩

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.nearby_open
#print axioms MHDFourCusp.MHD.General.Entry.Sample.choose_unit
#print axioms MHDFourCusp.MHD.General.Entry.Sample.scaled_twice
#print axioms MHDFourCusp.MHD.General.Entry.Sample.change_unit
#print axioms MHDFourCusp.MHD.General.Entry.Sample.nearby_scale
#print axioms MHDFourCusp.MHD.General.Entry.Sample.finite_backgrounds

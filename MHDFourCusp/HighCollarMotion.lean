import MHDFourCusp.HighCollarUniform
import MHDFourCusp.PressureValueTwoPoint
import MHDFourCusp.PressureTracePosition

/-! The longitudinal position of a physical collar point changes by
at most O(ε⁴⁹) across a trial. This crude bound suffices because the
entrance buffers have a fixed positive size. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box event)
open scoped ContDiff

theorem position_drift_between {i : Family} {κ R H : ℝ} (h : Radius i κ H) :
    ∃ C ≥ (0:ℝ), ∀ {ε D c : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {b : Box} {g : PressureRows.Chart},
      g.e = branch i ε →
      Top.Tube b g id rest κ R D c →
      ∀ s ∈ Icc b.start b.stop, ∀ t ∈ Icc s b.stop, ∀ z : Top.Cell b,
        |g.Φ (event t z)-g.Φ (event s z)| ≤ C/ε*(t-s) := by
  obtain ⟨r,_,_⟩ := h.region (by norm_num : (0:ℝ)<1) R
  have eq : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  rw [eq] at r
  obtain ⟨C,hC,price⟩ := Hierarchy.valueRhs_cost_scaled (N := 0) r.compact
    (fun z hz => r.smooth z (r.inside hz))
  refine ⟨C,hC,?_⟩
  intro ε D c he hu b g eg tube a ha t ht z
  let F := fun s => g.Φ (event s z)
  have hd (s : ℝ) (hs : s ∈ Icc a t) :=
    TerminalTrace.position_deriv (tube.smooth s ⟨ha.1.trans hs.1,hs.2.trans ht.2⟩ z z.property)
  have hb (s : ℝ) (hs : s ∈ Icc a t) : ‖deriv F s‖ ≤ C/ε := by
    rw [(hd s hs).deriv]
    have hmem := in_range (tube.close s ⟨ha.1.trans hs.1,hs.2.trans ht.2⟩ z z.property)
      (tube.bounded s ⟨ha.1.trans hs.1,hs.2.trans ht.2⟩ z z.property)
    have hp := (price ε he hu).bound _ hmem 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at hp
    rw [eg]
    exact (norm_snd_le _).trans hp
  have he' := (convex_Icc (𝕜 := ℝ) a t).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hd s hs).differentiableAt) hb (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simpa only [F,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] using he'

theorem position_drift_uniform {i : Family} {κ R H : ℝ} (h : Radius i κ H) :
    ∃ C ≥ (0:ℝ), ∀ {ε D c : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {b : Box} {g : PressureRows.Chart},
      g.e = branch i ε →
      Top.Tube b g id rest κ R D c →
      ∀ t ∈ Icc b.start b.stop, ∀ z : Top.Cell b,
        |g.Φ (event t z)-g.Φ (event b.start z)| ≤ C/ε*(t-b.start) := by
  obtain ⟨C,hC,hbound⟩ := position_drift_between (R := R) h
  refine ⟨C,hC,?_⟩
  intro ε D c he hu b g eg tube t ht z
  exact hbound he hu eg tube b.start (left_mem_Icc.mpr b.time) t ht z

theorem short_position_drift {i : Family} {κ R H : ℝ} (h : Radius i κ H) :
    ∃ C ≥ (0:ℝ), ∀ {ε D c : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {b : Box} {g : PressureRows.Chart}, g.e = branch i ε →
      Top.Tube b g id rest κ R D c → b.stop-b.start ≤ 2*ε^50 →
      ∀ t ∈ Icc b.start b.stop, ∀ z : Top.Cell b,
        |g.Φ (event t z)-g.Φ (event b.start z)| ≤ 2*C*ε^49 := by
  obtain ⟨C,hC,hp⟩ := position_drift_uniform h
  refine ⟨C,hC,?_⟩
  intro ε D c he hu b g eq tube dur t ht z
  have hD := hp he hu eq tube t ht z
  refine hD.trans ((mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 _).trans dur)
    (div_nonneg hC he.le)).trans_eq ?_)
  field_simp
  ring

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.short_position_drift

#print axioms MHDFourCusp.Terminal.EntranceCell.position_drift_between

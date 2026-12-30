import MHDFourCusp.GeneralInitial
import MHDFourCusp.GeneralInitialBounds
import MHDFourCusp.GeneralRegionalCosts
import MHDFourCusp.PlaneStep

/-!
# Physical plane solution from the full prescribed class

Solve the symmetric projected system. Its four fixed slots are frozen
by the time equation. The unrestricted smooth solution obtained by
fixing the passive parameter solves the true plane equations. The
smallness threshold is common to the compact family. The length of
the initial open time interval is allowed to depend on the data.
-/

set_option autoImplicit false
set_option maxHeartbeats 410000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Cusp Cusp.Cartesian Cusp.FullAtlas
open PlaneEquations (SolutionAt)
open PlaneRays (Profile Background)
open scoped ContDiff

variable {b ε : ℝ} {φ : ℝ → State}

theorem compact_trace (h : PlaneProfile φ) (b ε : ℝ) :
    IsCompact (range (data b φ ε)) := by
  obtain ⟨D,hD,hs⟩ := support_radius h
  have he : range (data b φ ε) = data b φ ε '' Icc (-D) (D+1) := by
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨x,rfl⟩
    rcases le_or_gt |x| D with hlo|hhi
    · exact ⟨x,⟨(abs_le.mp hlo).1,(abs_le.mp hlo).2.trans (le_add_of_nonneg_right zero_le_one)⟩,rfl⟩
    refine ⟨D+1,⟨by linarith,le_rfl⟩,?_⟩
    rw [data,data,hs x hhi,hs (D+1) ((lt_add_one D).trans_le (le_abs_self _))]
  rw [he]
  exact isCompact_Icc.image (data_smooth h b ε).continuous

theorem plane_start (h : PlaneProfile φ) (hg : ∀ x, data b φ ε x ∈ zone) :
    ∃ r > (0:ℝ), ∃ U : Profile, ContDiff ℝ ∞ U ∧ (∀ x, U (0,x) = data b φ ε x) ∧
      (∀ z, |z.1| < r → U z ∈ zone ∧ SolutionAt b U z) ∧
      Background (fun _ => r) U b zone := by
  have ho : zone ⊆ Ω := fun _ hu => hu.1.1
  obtain ⟨r,hr,U,hU⟩ := Cauchy.Native.initial_profile PlaneStep.symmetric
    zone_open ho (compact_trace h b ε) (range_subset_iff.mpr hg) (data_smooth h b ε)
    (mem_range_self) (data_flat h b ε)
  have hs := PlaneStep.atY_smooth hU.smooth 0
  have hu : ∀ z, |z.1| < r → PlaneStep.atY U 0 z ∈ zone ∧
      SolutionAt b (PlaneStep.atY U 0) z := by
    intro z hz
    apply PlaneStep.solution hU 0 _ (fun _ hv => hv.1) hz
    intro x
    simpa using data_plane h b ε x
  refine ⟨r,hr,PlaneStep.atY U 0,hs,?_,hu,?_⟩
  · intro x
    simpa [PlaneStep.atY] using hU.trace (event 0 x 0) (time_event _ _ _)
  · have hh (z) (hz : PlaneFlow.Below (fun _ => r) z) :=
      hu z (by rw [abs_of_nonneg hz.1]; exact hz.2)
    refine ⟨?_,fun z hz => (hh z hz).2,fun _ _ => Eventually.of_forall
      (fun _ => hs.contDiffAt),fun z hz => (hh z hz).1,
      fun i z hz => zone_speed i (hh z hz).1⟩
    intro x y
    rw [sub_self]
    positivity

theorem plane_start_compact {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {D : ℝ} (hb : ∀ p, b p ∈ fields)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) :
    ∃ e > (0:ℝ), ∀ ε ∈ Icc 0 e, ∀ p, ∃ r > (0:ℝ), ∃ U : Profile,
      ContDiff ℝ ∞ U ∧ (∀ x, U (0,x) = data (b p) (φ p) ε x) ∧
      (∀ z, |z.1| < r → U z ∈ zone ∧ SolutionAt (b p) U z) ∧
      Background (fun _ => r) U (b p) zone := by
  obtain ⟨e,he,he'⟩ := small_profile hb (profile_jets h hf) hs
  exact ⟨e,he,fun ε hε p => plane_start (h p) (he' p ε hε)⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.plane_start_compact

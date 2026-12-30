import MHDFourCusp.GeneralJetCompare
import MHDFourCusp.GeneralJetState

/-!
# Physical and frozen jets in a common product norm

The chart, the eight physical slots and the four normalized waves
are projected by fixed linear maps. This lets all derivative and
difference estimates refer to the same point of the true solution.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set Triple
open PlaneEquations (Point Field Scalar pulled)
open Interaction (spacing graph)
open scoped ContDiff

def viewJ : Variables →L[ℝ] ℝ := ContinuousLinearMap.fst _ _ _
def viewU : Variables →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ State (Family → ℝ)).comp (ContinuousLinearMap.snd _ _ _)
def viewW (j : Family) : Variables →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Family => ℝ) j).comp
    ((ContinuousLinearMap.snd ℝ State (Family → ℝ)).comp (ContinuousLinearMap.snd _ _ _))

theorem variables_le {C : ℝ} {z : Triple Variables}
    (hj : ‖linear viewJ z‖ ≤ C) (hu : ‖linear viewU z‖ ≤ C)
    (hw : ∀ j, ‖linear (viewW j) z‖ ≤ C) : ‖z‖ ≤ C := by
  have hc := (norm_nonneg _).trans hj
  have h₁ := Triple.norm_le.mp hj
  have h₂ := Triple.norm_le.mp hu
  have h₃ (j) := Triple.norm_le.mp (hw j)
  rw [Triple.norm_le]
  simp only [Prod.norm_def,max_le_iff]
  exact ⟨⟨h₁.1,h₂.1,(pi_norm_le_iff_of_nonneg hc).mpr (fun j => (h₃ j).1)⟩,
    ⟨h₁.2.1,h₂.2.1,(pi_norm_le_iff_of_nonneg hc).mpr (fun j => (h₃ j).2.1)⟩,
    ⟨h₁.2.2,h₂.2.2,(pi_norm_le_iff_of_nonneg hc).mpr (fun j => (h₃ j).2.2)⟩⟩

theorem linear_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (z w : Triple E) :
    linear L (z-w) = linear L z - linear L w := by
  simp [linear]

theorem free_smooth {φ : ℝ → State} (hf : PlaneProfile φ) (b : ℝ) (i : Family) :
    ContDiff ℝ ∞ (free b φ i) := by
  refine contDiff_const.prodMk (contDiff_const.prodMk (contDiff_pi.mpr fun j => ?_))
  exact (wave_smooth hf b j).comp (contDiff_fst.prodMk
    (contDiff_snd.add (contDiff_const.mul contDiff_fst)))

theorem physical_wave_smooth {U : Field} {z : Point} (j : Family)
    (hs : ContDiffAt ℝ ∞ U z) (ho : U z ∈ oblique) :
    ContDiffAt ℝ ∞ (PlaneEquations.wave U j) z :=
  ((magnetosonicRow_smooth j ho).comp z hs).clm_apply (dir_smooth (0,1) hs)

theorem nonlinear_smooth {U : Field} {x : Scalar} (ε : ℝ) {q : Point}
    (hx : ContDiffAt ℝ ∞ x q) (hs : ContDiffAt ℝ ∞ U (graph x q))
    (ho : U (graph x q) ∈ oblique) :
    ContDiffAt ℝ ∞ (nonlinear U x ε) q := by
  have hg : ContDiffAt ℝ ∞ (graph x) q := contDiffAt_fst.prodMk hx
  refine (dir_smooth (0,1) hx).prodMk ((hs.comp q hg).prodMk (contDiffAt_pi.mpr fun j => ?_))
  exact ((physical_wave_smooth j hs ho).comp q hg).div_const ε

variable {φ : ℝ → State} {b C ε : ℝ} {i : Family} {q : Point} {U : Field} {x : Scalar}

theorem variable_distance
    (hn : ContDiffAt ℝ ∞ (nonlinear U x ε) q) (hf : PlaneProfile φ)
    (hj : ‖lift (0,1) (spacing x) q - ((1,0,0) : Triple ℝ)‖ ≤ C)
    (hu : ‖lift (0,1) (pulled U x) q - ((background b,0,0) : Triple State)‖ ≤ C)
    (hw : ∀ j, ‖lift (0,1) (fun y => PlaneEquations.wave U j (graph x y) / ε) q -
      lift (0,1) (fun y : Point => wave b φ j (ray b i y.2 y.1)) q‖ ≤ C) :
    ‖lift (0,1) (nonlinear U x ε) q - lift (0,1) (free b φ i) q‖ ≤ C := by
  have hs := (free_smooth hf b i).contDiffAt (x := q)
  refine variables_le ?_ ?_ ?_
  · rw [linear_sub,← lift_linear _ _ hn,← lift_linear _ _ hs]
    change ‖lift (0,1) (spacing x) q - lift (0,1) (fun _ => (1:ℝ)) q‖ ≤ C
    rwa [Triple.lift_const]
  · rw [linear_sub,← lift_linear _ _ hn,← lift_linear _ _ hs]
    change ‖lift (0,1) (pulled U x) q - lift (0,1) (fun _ => background b) q‖ ≤ C
    rwa [Triple.lift_const]
  · intro j
    rw [linear_sub,← lift_linear _ _ hn,← lift_linear _ _ hs]
    exact hw j

theorem free_norm (hf : PlaneProfile φ) (hc : 1 ≤ C) (hu : ‖background b‖ ≤ C)
    (hw : ∀ j m, m ≤ 2 → ∀ y, |iteratedDeriv m (deriv (projection b φ j)) y| ≤ C)
    (i : Family) (q : Point) :
    ‖lift (0,1) (free b φ i) q‖ ≤ C := by
  have hs := (free_smooth hf b i).contDiffAt (x := q)
  have h₀ := zero_le_one.trans hc
  refine variables_le ?_ ?_ ?_
  · rw [← lift_linear _ _ hs]
    change ‖lift (0,1) (fun _ => (1:ℝ)) q‖ ≤ C
    rw [Triple.lift_const,Triple.norm_le]
    simpa using And.intro hc h₀
  · rw [← lift_linear _ _ hs]
    change ‖lift (0,1) (fun _ => background b) q‖ ≤ C
    rw [Triple.lift_const,Triple.norm_le]
    simpa using And.intro hu h₀
  · intro j
    rw [← lift_linear _ _ hs]
    change ‖lift (0,1) (fun y : Point => wave b φ j (ray b i y.2 y.1)) (q.1,q.2)‖ ≤ C
    rw [free_lift hf]
    exact scalar_le.mpr ⟨hw j 0 (by decide) _,hw j 1 (by decide) _,hw j 2 le_rfl _⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.variable_distance
#print axioms MHDFourCusp.MHD.General.free_norm

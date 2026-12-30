import MHDFourCusp.MixedUniform
import MHDFourCusp.PlaneDevelopment
import MHDFourCusp.TiltedPositiveClockJets
import MHDFourCusp.PressureSmoothPacked

/-!
# Lifting the mixed plane estimates to arbitrary Cartesian words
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
variable {S E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p : S → Point} {N k : ℕ} {r : S → ℝ} {f : S → Point → E}

theorem proj_step {f : Commuted.Field} {x : Point}
    (h : Mixed.Local f (planeProj x)) (i : Index) :
    step i (f ∘ planeProj) =ᶠ[𝓝 x] (Commuted.D (planeProj (Cartesian.e i)) f) ∘ planeProj := by
  filter_upwards [planeProj.continuous.continuousAt.eventually h] with y hy
  exact DFunLike.congr_fun (((hy.differentiableAt (by simp)).hasFDerivAt.comp y
    planeProj.hasFDerivAt).fderiv) (Cartesian.e i)

theorem plane_word {f : Commuted.Field} {x : Point} (h : Mixed.Local f (planeProj x))
    (α : Word) :
    PressureWord.jet α (f ∘ planeProj) x = 0 ∨
    ∃ l m : ℕ, l+m = α.length ∧ PressureWord.jet α (f ∘ planeProj) x = Mixed.part l m f (planeProj x) := by
  induction α generalizing f with
  | nil => exact .inr ⟨0,0,rfl,rfl⟩
  | cons i α ih =>
    rw [jet_cons,(jet_congr (proj_step h i) α).eq_of_nhds]
    cases i with
    | none =>
      rw [planeProj_time]
      rcases ih (h.deriv (1,0)) with eq|⟨l,m,len,eq⟩
      · exact .inl eq
      exact .inr ⟨l,m+1,by simp; omega,eq.trans (Mixed.part_succ h l m).symm⟩
    | some j =>
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [planeProj_long]
        rcases ih (h.deriv (0,1)) with eq|⟨l,m,len,eq⟩
        · exact .inl eq
        exact .inr ⟨l+1,m,by simp; omega,by rw [Mixed.part,Mixed.label_succ]; exact eq⟩
      · rw [planeProj_trans]
        left
        have hz : (Commuted.D 0 f) ∘ planeProj = fun _ => (0:ℝ) := by
          funext y; simp [Commuted.D]
        rw [hz,jet_zero]

theorem scaled_lift {g : S → Commuted.Field} {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ s, 0 < r s) (hs : ∀ s, Mixed.Local (g s) (planeProj (p s)))
    (bound : ∀ s l m, l+m ≤ N → |Mixed.part l m (g s) (planeProj (p s))| ≤ B*r s) :
    SmoothJetBound p N (fun s y => (r s)⁻¹ * g s (planeProj y)) := by
  have sm (s) : ContDiffAt ℝ ∞ (g s ∘ planeProj) (p s) :=
    (hs s).here.comp _ planeProj.contDiff.contDiffAt
  refine ⟨fun s => contDiffAt_const.mul (sm s),?_⟩
  intro α len
  refine ⟨B,hB,fun s => ?_⟩
  let L := (r s)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  change ‖PressureWord.jet α (fun y => L ((g s ∘ planeProj) y)) (p s)‖ ≤ B
  rw [show PressureWord.jet α (fun y => L ((g s ∘ planeProj) y)) (p s) =
    L (PressureWord.jet α (g s ∘ planeProj) (p s)) from jet_linear (sm s) L α]
  rcases plane_word (hs s) α with eq|⟨l,m,h,eq⟩
  · rwa [eq,map_zero,norm_zero]
  rw [eq]
  change ‖(r s)⁻¹ * Mixed.part l m (g s) (planeProj (p s))‖ ≤ B
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (hr s)),← div_eq_inv_mul]
  exact (div_le_iff₀ (hr s)).mpr (bound _ l m (h.trans_le len))

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.proj_step
#print axioms MHDFourCusp.MHD.General.Entry.plane_word
#print axioms MHDFourCusp.MHD.General.Entry.scaled_lift

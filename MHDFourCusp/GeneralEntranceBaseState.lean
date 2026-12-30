import MHDFourCusp.GeneralEntranceRaw

/-!
# Bounded derivatives of the normalized state in characteristic coordinates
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
local notation (name := entryBaseState) "Σ₁" => Sample c i B J N k n

def basic (s : Σ₁) (x : Point) := s.state (planeProj x)
def centered (s : Σ₁) (x : Point) := s.ε⁻¹ • (s.basic x-background s.b)

theorem centered_value : Bound (fun s : Σ₁ => s.centered s.raw) := by
  refine ⟨max B 0,le_max_right _ _,fun s => ?_⟩
  change ‖s.centered s.raw‖ ≤ _
  rw [centered,basic,s.proj,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),
    ← div_eq_inv_mul]
  exact ((div_le_iff₀ s.pos).mpr s.close).trans (le_max_left _ _)

theorem basic_smooth (s : Σ₁) : ContDiffAt ℝ ∞ s.basic s.raw := by
  have sm : ContDiffAt ℝ ∞ s.state (planeProj s.raw) := by
    rw [s.proj]
    have h := s.near.self_of_nhds
    exact h.2.2.1.comp _ (contDiffAt_fst.prodMk h.2.2.2)
  exact sm.comp _ planeProj.contDiff.contDiffAt

theorem center_step (s : Σ₁) (l : Slot) (j : Index) :
    step j (fun x => s.centered x l) =ᶠ[𝓝 s.raw] fun x =>
      s.ε⁻¹ * Commuted.D (planeProj (Cartesian.e j)) (fun q => s.state q l) (planeProj x) := by
  have sm : Mixed.Local (fun q => s.state q l) (planeProj s.raw) := by
    rw [s.proj]; exact s.smooth_state l
  filter_upwards [proj_step sm j,planeProj.continuous.continuousAt.eventually sm] with y hy sy
  let g := (fun q => s.state q l) ∘ planeProj
  have h : DifferentiableAt ℝ g y :=
    ((sy.differentiableAt (by simp)).comp y planeProj.differentiableAt)
  change step j (fun x => s.ε⁻¹ * (g x-background s.b l)) y = s.ε⁻¹ * _
  simp only [Function.comp_apply] at hy
  rw [← hy]
  exact DFunLike.congr_fun ((h.hasFDerivAt.sub_const (background s.b l)).const_mul
    s.ε⁻¹).fderiv (Cartesian.e j)

theorem center_words : SmoothJetBound raw (N+1) (centered : Σ₁ → Point → State) := by
  apply all_bits
  intro l
  have sm (s : Σ₁) : ContDiffAt ℝ ∞ (fun y => s.centered y l) s.raw :=
    (coord l).contDiff.contDiffAt.comp (f := s.centered) s.raw
      (contDiffAt_const.smul (s.basic_smooth.sub contDiffAt_const))
  have value : Bound (fun s : Σ₁ => s.centered s.raw l) :=
    (show Bound (fun _ : Σ₁ => coord l) from
      ⟨‖coord l‖,norm_nonneg _,fun _ => le_rfl⟩).apply centered_value
  refine unsplit sm value ?_
  intro j
  cases j with
  | none =>
    have h₀ : SmoothJetBound raw N (fun (s : Σ₁) y =>
        (s.ε^1)⁻¹ • Mixed.time (fun q => s.state q l) (planeProj y)) :=
      lower_power pos unit (by decide : 1 ≤ 3) (state_time_words l)
    apply h₀.germ
    intro s
    simpa only [planeProj_time,pow_one,smul_eq_mul,Mixed.time] using s.center_step l none
  | some j =>
    refine Fin.cases ?_ (fun j => ?_) j
    · apply (state_label_words (c := c) (i := i) (B := B) (J := J) (N := N)
        (k := k) (n := n) l).germ
      intro s
      simpa only [planeProj_long,Commuted.L] using s.center_step l (some 0)
    · apply (SmoothJetBound.const (0:ℝ)).germ
      intro s
      simpa only [planeProj_trans,Commuted.D,map_zero,mul_zero] using
        s.center_step l (some j.succ)

theorem base_words : SmoothJetBound raw (N+1) (basic : Σ₁ → Point → State) := by
  have hb : SmoothJetBound raw (N+1) (fun (s : Σ₁) _ => background s.b) :=
    SmoothJetBound.const_family (in_compact backgrounds_compact
      (fun s => ⟨s.b,s.ready.inlet.hb,rfl⟩))
  apply (((epsilon_words _).smul center_words).add hb).germ
  intro s
  filter_upwards with y
  rw [centered,smul_inv_smul₀ s.pos.ne',sub_add_cancel]

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.centered_value
#print axioms MHDFourCusp.MHD.General.Entry.Sample.basic_smooth
#print axioms MHDFourCusp.MHD.General.Entry.Sample.center_step
#print axioms MHDFourCusp.MHD.General.Entry.Sample.center_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.base_words

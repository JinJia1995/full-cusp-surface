import MHDFourCusp.EntranceCellLow

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure MHD.PlaneEquations Regional ClockVariation
open PressureRows (Args Chart Slopes)
open scoped ContDiff

/-- A two-sided version of the physical branch compression statement.
The neighborhood is fixed before choosing the amplitude or the cut. -/
theorem two_sided_branch_compression (i : Family) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r > 0, ∀ {ε : ℝ} {q : PressureRows.Chart} {x : Cusp.Cartesian.Space 2},
      0 < ε → q.e = branch i ε → dist (q.args x) (rest,0) ≤ r →
      (1-δ) * (ε*i.k) ≤ -(q.frame x).ΛU (q.frame x).R ∧
        -(q.frame x).ΛU (q.frame x).R ≤ (1+δ) * (ε*i.k) := by
  obtain ⟨hs,hv,_⟩ := (fixedSelection i).branch.smooth.self_of_nhds
  have hh : ContDiffAt ℝ ∞ (compression i) (rest,(0 : Slopes)) :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply (hv.prodMk contDiffAt_const)
  have hcont : ContinuousAt (fun z => |compression i z + i.k|) (rest,(0 : Slopes)) :=
    (hh.continuousAt.add continuousAt_const).abs
  have hrest : |compression i (rest,(0 : Slopes)) + i.k| < δ*i.k := by
    rw [at_rest, neg_add_cancel, abs_zero]
    exact mul_pos hδ i.k_pos
  obtain ⟨r,hr,hnear⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hcont.eventually (gt_mem_nhds hrest))
  refine ⟨r,hr,?_⟩
  intro ε q x hε he hdist
  have hq : (q.frame x).ΛU (q.frame x).R = ε * compression i (q.args x) := by
    change fderiv ℝ q.e.speed (q.args x) (q.e.vector (q.args x),0) = _
    rw [he]
    let e := (fixedSelection i).e
    change fderiv ℝ e.speed (q.args x) (ε • e.vector (q.args x),(0:Slopes)) =
      ε * fderiv ℝ e.speed (q.args x) (e.vector (q.args x),(0:Slopes))
    rw [show (ε • e.vector (q.args x),(0:Slopes)) = ε • (e.vector (q.args x),(0:Slopes))
      by rw [Prod.smul_mk,smul_zero], map_smul, smul_eq_mul]
  have hb : |compression i (q.args x) + i.k| < δ*i.k := @hnear (q.args x) (Metric.mem_closedBall.mpr hdist)
  obtain ⟨hl,hu⟩ := abs_le.mp hb.le
  have hl' := mul_le_mul_of_nonneg_left hl hε.le
  have hu' := mul_le_mul_of_nonneg_left hu hε.le
  rw [hq]
  constructor <;> nlinarith only [hl',hu']

/-- Keep the four independent distortions separate: lapse range,
clock-slope factor, branch compression range, quadratic metric loss. -/
theorem four_factor_signed_budget (f₁ f₂ f₃ f₄ : ℝ)
    (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) (h₃ : 0 ≤ f₃) (h₄ : 0 ≤ f₄)
    (b₁ : f₁ ≤ 101/100) (b₂ : f₂ ≤ 101/100) (b₃ : f₃ ≤ 101/100)
    (b₄ : f₄ ≤ 101/100) :
    f₁*f₂*f₃*f₄ ≤ 21/20 := by
  calc
    _ ≤ (101/100 : ℝ)*(101/100)*(101/100)*(101/100) := by
      refine mul_le_mul (mul_le_mul (mul_le_mul b₁ b₂ h₂ (by norm_num)) b₃ h₃ (by norm_num))
        b₄ h₄ (by norm_num)
    _ ≤ _ := by norm_num

end MHDFourCusp.Terminal.EntranceCell

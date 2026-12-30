import MHDFourCusp.PowerRecovery
import MHDFourCusp.RegularGradient

/-!
# Physical estimates using either the exterior waves or a single chart

The first derivative has one integrable denominator. The remaining
derivatives are allowed to lose a fixed power per order. No estimate
here involves the distance to the particular example background.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8400
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology RegularCost PlaneEquations
open PlaneRays (Background X α)
open PlaneFlow (Below)
open Interaction (graph)
open Wall (mhd spatial)
open scoped ContDiff

variable {b ε B C : ℝ} {K : Set State} {U : PlaneRays.Profile} {N : ℕ}
  {T : ℝ → ℝ} {t : Family → ℝ} {i : Family} {z : Point}

def LocalControl (N : ℕ) (ε B C : ℝ) (t : Family → ℝ) (U : PlaneRays.Profile) (z : Point) :=
  Entry.All U N z (C*ε) ∨ ∃ i,
    ε*(|t i-z.1|+ε^50) ≤ B*Bootstrap.J (X U) (α U) i z ∧
    Mixed.Bounds i U (X U i) (Bootstrap.q (α U) i z) N 3 C ε

theorem strip_size {b : ℝ} {n p : ℕ} (hb : 0 < B) (he : 0 < ε)
    (bg : Background T U b K) (hz : Below T z)
    (hm : Mixed.Bounds i U (X U i) (Bootstrap.q (α U) i z) n p B ε) :
    Bootstrap.J (X U) (α U) i z * size U z ≤ scale B * ε := by
  let q := Bootstrap.q (α U) i z
  have hx : X U i (z.1,α U i z) = z.2 := (bg.velocity i).at_end hz
  have hg : Interaction.graph (X U i) q = z := Prod.ext rfl hx
  have hu : DifferentiableAt ℝ U (Interaction.graph (X U i) q) := hg.symm ▸ (bg.physical _ hz).diff
  have hh : DifferentiableAt ℝ (X U i) q := (bg.characteristic i hz).diff
  have hp : DifferentiableAt ℝ (pulled U (X U i)) q :=
    hu.comp _ (Interaction.graph_hasFDerivAt hh).differentiableAt
  have hu' : ‖fderiv ℝ (pulled U (X U i)) q (0,1)‖ ≤ Real.sqrt (Fintype.card Slot) * (B*ε) := by
    refine Physical.vector_bound (mul_pos hb he).le ?_
    intro j
    have h₁ := hm (.stateLabel j) 0 0 (Nat.zero_le n)
    change |fderiv ℝ (coord j ∘ pulled U (X U i)) q (0,1)| ≤ B*ε at h₁
    rw [fderiv_comp q (coord j).differentiableAt hp,(coord j).fderiv] at h₁
    rw [Real.norm_eq_abs]
    exact h₁
  rw [pulled,(Interaction.graph_derivatives hh hu).2,hg,norm_smul,Real.norm_eq_abs,
    ← mul_assoc] at hu'
  exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) hu'

theorem wave_cost (hc : IsCompact K) (ho : K ⊆ oblique) :
    ∃ M ≥ (0:ℝ), ∀ (U : PlaneRays.Profile) z b₀, SolutionAt b₀ U z → U z ∈ K →
      ∀ b : ℝ, 0 ≤ b → (∀ i, |PlaneEquations.wave U i z| ≤ b) → size U z ≤ M*b := by
  choose m hm using fun i => hc.exists_bound_of_continuousOn
    (show ContinuousOn (column i) K from fun _ hu =>
      (column_smooth i (ho hu)).continuousAt.continuousWithinAt)
  refine ⟨∑ i, |m i|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro U z b₀ hz hu b h₀ hw
  rw [size,hz.decomposition,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul ((hm i _ hu).trans (le_abs_self _)) (hw i) (abs_nonneg _) (abs_nonneg _)

theorem point_gradient (compact : IsCompact K) (zone : K ⊆ oblique)
    (hB : 0 < B) (hC : 0 < C) :
    ∃ M > (0:ℝ), ∀ {T : ℝ → ℝ} {U b ε t z}, 0 < ε → Background T U b K → Below T z →
      LocalControl N ε B C t U z → size U z ≤ majorant ε M t z.1 := by
  obtain ⟨F,hF,fee⟩ := wave_cost compact zone
  let M := max (F*C) (B*scale C)
  have hM : 0 < M := (mul_pos hB (scale_pos hC)).trans_le (le_max_right _ _)
  refine ⟨M,hM,?_⟩
  intro T U b ε t z he bg hz cost
  rcases cost with all | ⟨i,gap,mix⟩
  · have bound := fee U z b (bg.physical _ hz) (bg.states _ hz)
      (C*ε) (mul_pos hC he).le (fun j => all j 0 (Nat.zero_le N))
    exact bound.trans (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right
      (le_max_left _ _) he.le).trans (majorant_base he hM.le t _))
  have hl := strip_size hC he bg hz mix
  have ht := mul_le_mul_of_nonneg_right gap (show 0 ≤ size U z from norm_nonneg _)
  refine le_trans ?_ (majorant_single he hM.le t z.1 i)
  rw [RegularCost.kernel,← div_eq_mul_inv,le_div_iff₀ (add_pos_of_nonneg_of_pos
    (abs_nonneg _) (pow_pos he _))]
  apply le_of_mul_le_mul_left _ he
  have hm : B*scale C ≤ M := le_max_right _ _
  linarith only [ht,mul_le_mul_of_nonneg_left hl hB.le,mul_le_mul_of_nonneg_right hm he.le]

theorem point_derivatives (N : ℕ) (compact : IsCompact K) (zone : K ⊆ oblique)
    (hB : 0 < B) (hC : 0 < C) :
    ∃ H > (0:ℝ), ∀ {T : ℝ → ℝ} {U b ε t z}, ε ∈ Ioc (0:ℝ) 1 →
      Background T U b K → Below T z → LocalControl N ε B C t U z →
      ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k U z‖ ≤ H*(ε^(102*k))⁻¹ := by
  obtain ⟨D,hd,charge⟩ := PowerRecovery.Chart.uniform N hC.le (inv_pos.mpr hB)
  obtain ⟨H,hH,get⟩ := PowerRecovery.recover N compact zone (add_nonneg hC.le hd)
  refine ⟨H+1,by positivity,?_⟩
  intro T U b ε t z he bg hz cost k hk
  have eq : ε^(102*k) = ((ε^51)^2)^k := by rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
  rw [eq]
  have pos := pow_pos he.1 51
  have sm := pow_le_one₀ he.1.le he.2 (n := 51)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (inv_nonneg.mpr (pow_pos (sq_pos_of_pos pos) _).le))
  apply get U z _ pos sm (Entry.regular bg hz) (bg.states _ hz) _ k hk
  intro j m hm
  have one : 1 ≤ ((ε^51)⁻¹)^(2*m+1) := one_le_pow₀ (one_le_inv₀ pos |>.mpr sm)
  rcases cost with all | ⟨i,gap,mix⟩
  · exact (all j m hm).trans ((mul_le_of_le_one_right hC.le he.2).trans
      ((le_add_of_nonneg_right hd).trans (le_mul_of_one_le_right (add_nonneg hC.le hd) one)))
  let q := Bootstrap.q (α U) i z
  have heq : graph (X U i) q = z := bg.event_end i hz
  have reg : Wall.Regular mhd U (graph (X U i) q) := heq.symm ▸ Entry.regular bg hz
  have hx : Mixed.Local (X U i) q :=
    ((bg.velocity i).travel hz).near.mono fun _ hv => hv.smooth
  have low : B⁻¹*ε^51 ≤ Bootstrap.J (X U) (α U) i z := by
    rw [inv_mul_le_iff₀ hB,show ε^51 = ε*ε^50 by ring]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) he.1.le).trans gap
  let s : PowerRecovery.Chart N C B⁻¹ :=
    ⟨ε^51,pos,sm,i,U,X U i,q,ε,3,he.1.le,he.2,hx,reg,low,mix⟩
  have hb := charge s j m hm
  change |spatial mhd j m U (graph (X U i) q)| ≤ D*((ε^51)⁻¹)^(2*m+1) at hb
  rw [heq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (zero_le_one.trans one))

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.point_gradient
#print axioms MHDFourCusp.MHD.General.point_derivatives

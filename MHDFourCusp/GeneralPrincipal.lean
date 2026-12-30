import MHDFourCusp.GeneralPrior

/-!
# The principal wave and spacing on a regular subgraph

The true amplitude has derivative bounded by H ε^(n+1) along the
principal ray. Integrate this estimate first, then use the improved
amplitude in the single principal term of the spacing equation.
The leading spacing constant is independent of the bootstrap bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace MHDFourCusp.MHD.General.Slice
open PlaneEquations (Point)
open Set Bootstrap StrongEstimate
open PlaneFlow (Below)
open PlaneRays (Profile X α event)
open PlaneEquations (amplitude weak)
open scoped ContDiff

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {φ : ℝ → State}
    {b τ I A δ ε B L r H G : ℝ} {N n : ℕ} {z : Point} {i : Family}

variable (s : Slice T K U b φ N n τ I A δ ε)
include s

theorem principal (sz : Size n I B H L ε) (co : Coeff K G)
    (hu : ∀ d : PureTime.Input K N B, PureTime.Pure d H)
    (hz : Below T z) (ht : τ ≤ z.1) (hl : z.1-τ ≤ L/ε)
    (early : Earlier U N n τ r A B ε z) (hi : |α U i z| ≤ A) :
    |amp U (X U) (α U) i z - ε*deriv (projection b φ i) (α U i z)| ≤ (I+H*L)*ε^2 ∧
    |amp U (X U) (α U) i z| ≤ (I+(I+H*L)*ε)*ε ∧
    |J (X U) (α U) i z| ≤ Jlead G I L + Jerror G I B H L * ε := by
  let a := α U i z
  let g := deriv (projection b φ i) a
  have sub : Icc τ z.1 ⊆ Icc 0 z.1 := Icc_subset_Icc_left s.entry.time_pos.le
  have hy (t) (h₁ : t ∈ Icc τ z.1) := s.bg.event_below i hz (sub h₁)
  have eq (t) (h₁ : t ∈ Icc τ z.1) :
      q (α U) i (event U i z t) = (t,a) :=
    Prod.ext rfl (s.bg.own_label i hz (sub h₁))
  have ray (t) (h₁ : t ∈ Icc τ z.1) :
      PlaneEquations.CharacteristicAt i U (X U i) (t,a) := by
    rw [← eq t h₁]
    exact s.bg.characteristic i (hy t h₁)
  have sol (t) (h₁ : t ∈ Icc τ z.1) :
      PlaneEquations.SolutionAt b U (Interaction.graph (X U i) (t,a)) :=
    s.bg.physical _ (hy t h₁)
  have raw (t) (h₁ : t ∈ Ico τ z.1) :
      WeakEstimate.RawStrip i U (X U i) (t,a) N n B ε := by
    have h₂ := Ico_subset_Icc_self h₁
    have prev := early _ ⟨s.bg.event_cone i hz (sub h₂),h₁.1⟩ h₁.2
    rw [← eq t h₂]
    exact (prev.inside i (by rw [s.bg.own_label i hz (sub h₂)]; exact hi)).raw
  have hX (t) (h₁ : t ∈ Icc τ z.1) : ContDiffAt ℝ ∞ (X U i) (t,a) := by
    rw [← eq t h₁]
    exact (s.regular (hy t h₁)).forward i
  let input (t) (h₁ : t ∈ Ico τ z.1) :=
    let h₂ := Ico_subset_Icc_self h₁
    (raw t h₁).input sz.pos.le sz.small (le_trans (by decide) sz.order)
      (sol t h₂) (ray t h₂) (s.bg.smooth _ (hy t h₂)).self_of_nhds (hX t h₂)
      (s.bg.states _ (hy t h₂))
  have hτ := left_mem_Icc.mpr ht
  have h₀ := hy τ hτ
  have he := s.bg.own_label i hz (sub hτ)
  have ha : |α U i (event U i z τ)| ≤ A := by rwa [he]
  have initv : |amplitude i U (X U i) (τ,a) - ε*g| ≤ I*ε^2 := by
    have h := s.wave _ h₀ rfl i ha
    rwa [amp,eq τ hτ,he] at h
  have initJ : |Interaction.spacing (X U i) (τ,a) - 1| ≤ I*ε := by
    have h := s.spacing _ h₀ rfl i ha
    rwa [J,eq τ hτ] at h
  have hv (t) (h₁ : t ∈ Icc τ z.1) :
      DifferentiableAt ℝ (amplitude i U (X U i)) (t,a) := by
    have h := sol t h₁
    exact (Interaction.spacing_differentiable (ray t h₁).smooth).mul
      ((Interaction.component_differentiable h.smooth (h.row_diff i) (0,1)).comp _
        (Interaction.graph_hasFDerivAt (ray t h₁).diff).differentiableAt)
  have dv (t) (h₁ : t ∈ Ico τ z.1) :
      ‖fderiv ℝ (amplitude i U (X U i)) (t,a) (1,0)‖ ≤ H*(ε*ε^n) := by
    rw [Real.norm_eq_abs]
    exact ((hu (input t h₁)).orders (m := 1) le_rfl (by omega)).2.2
  have hH := sz.bootstrap.trans sz.coeff
  have hp := sz.pos
  have changev (t) (h₁ : t ∈ Icc τ z.1) :
      |amplitude i U (X U i) (t,a) - ε*g| ≤ (I+H*L)*ε^2 := by
    have len := sz.duration ((sub_le_sub_right h₁.2 τ).trans hl) (sub_nonneg.mpr h₁.1)
    have h := along_label hv dv h₁
    rw [Real.norm_eq_abs] at h
    refine (abs_sub_le _ _ _).trans ((add_le_add h initv).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left len (show 0 ≤ H*ε by positivity)]
  have boundv (t) (h₁ : t ∈ Icc τ z.1) :
      |amplitude i U (X U i) (t,a)| ≤ (I+(I+H*L)*ε)*ε := by
    have h : |ε*g| ≤ ε*I := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (s.profile i a hi) hp.le
    have he' := abs_sub_le (amplitude i U (X U i) (t,a)) (ε*g) 0
    rw [sub_zero,sub_zero] at he'
    exact he'.trans ((add_le_add (changev t h₁) h).trans_eq (by ring))
  have dJ (t) (h₁ : t ∈ Ico τ z.1) :
      ‖fderiv ℝ (Interaction.spacing (X U i)) (t,a) (1,0)‖ ≤
        G*((I+(I+H*L)*ε)*ε) + B*(StrongEstimate.total G*(B*ε^n)) := by
    have h₂ := Ico_subset_Icc_self h₁
    let d := input t h₁
    have hs := co.speed _ d.state i
    have hw := sum_bound
      (r := fun j => PlaneEquations.speedDerivative i (PlaneEquations.pulled U (X U i) (t,a)) j)
      (w := fun j => PlaneEquations.weak i U (X U i) j (t,a))
      (fun j => by rw [Real.norm_eq_abs]; exact hs j)
      (fun j => (d.waves sz.bootstrap le_rfl j).bound 0 (Nat.zero_le _))
    simp only [smul_eq_mul,Real.norm_eq_abs,mul_comm (PlaneEquations.weak _ _ _ _ _)] at hw
    rw [(ray t h₂).spacing_eq (sol t h₂),Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hs i) (boundv t h₂) (abs_nonneg _) co.nonneg
    · rw [abs_mul]
      exact mul_le_mul d.J0 hw (abs_nonneg _) sz.bootstrap
  have hend := right_mem_Icc.mpr ht
  refine ⟨changev _ hend,boundv _ hend,?_⟩
  have hd := along_label (fun t h₁ => Interaction.spacing_differentiable (ray t h₁).smooth) dJ hend
  rw [Real.norm_eq_abs] at hd
  have h := abs_sub_le (Interaction.spacing (X U i) (z.1,a)) 1 0
  rw [sub_zero,sub_zero,abs_one] at h
  refine h.trans (add_le_add_right
    ((abs_sub_le _ _ _).trans (add_le_add hd initJ)) _ |>.trans ?_)
  have hG := co.nonneg
  have hT := co.total_nonneg
  have hB := sz.bootstrap
  have hI := sz.init
  have hL := sz.length
  have h₁ := mul_le_mul_of_nonneg_left (sz.product hl)
    (show 0 ≤ G*(I+(I+H*L)*ε) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (sz.duration hl (sub_nonneg.mpr ht))
    (show 0 ≤ B^2*StrongEstimate.total G by positivity)
  unfold Jlead Jerror
  linarith only [h₁,h₂]

end MHDFourCusp.MHD.General.Slice
end

#print axioms MHDFourCusp.MHD.General.Slice.principal

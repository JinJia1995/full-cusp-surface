import MHDFourCusp.TiltedRestart27Taper
import MHDFourCusp.TiltedRestart27RepairMass
import MHDFourCusp.CollarCenteredCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Approximation in the exact initial Sobolev norm

Convergence in the datum norm and equality on arbitrary finite strips
are simultaneous. For the strict initial ball, localization preserves
the original exponent, radius and derivative order.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Solenoidal
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open Chain (directional mixed)
open GraphStep (Periods)
open Divergence (datumDiv)
open scoped ContDiff

variable {ξ : Space → State} {N P : ℕ} {R ε : ℝ}

theorem density_pos (N : ℕ) (ξ : Space → State) (x : Space) : 0 ≤ datumDensity N ξ x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem density_cont (N : ℕ) (smooth : ContDiff ℝ ∞ ξ) : Continuous (datumDensity N ξ) := by
  unfold datumDensity
  exact continuous_finset_sum _ fun i _ =>
    (Embedding.mixed_smooth spatialAxis _ smooth).continuous.norm.pow 2

private theorem product_sq {f : Space → ℝ} {C : ℝ}
    (hf : ContDiff ℝ ∞ f) (smooth : ContDiff ℝ ∞ ξ) (hC : 0 ≤ C)
    (bound : ∀ β : List (Fin 3), β.length ≤ N → ∀ x : Space, ‖mixed spatialAxis β f x‖ ≤ C)
    {α : List (Fin 3)} (hα : α.length ≤ N) (z : Space) :
    ‖cylinderJet α (fun y => f y • ξ y) z‖^2 ≤ (2^N*C)^2 * datumDensity N ξ z := by
  have hz := density_pos N ξ z
  have b := LocalConstruction.mixed_smul_local_bound α z hC hf.contDiffAt smooth.contDiffAt
    (fun β hβ => bound β (hβ.trans hα) z)
    (fun β hβ => Real.le_sqrt_of_sq_le (word_sq ξ z (hβ.trans hα)))
  have le : ‖cylinderJet α (fun y => f y • ξ y) z‖ ≤
      (2^N*C) * Real.sqrt (datumDensity N ξ z) := by
    rw [mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hα)
      (mul_nonneg hC (Real.sqrt_nonneg _)))
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hz])

private theorem difference_sq (v w : State) : ‖v-w‖^2 ≤ 2*(‖v‖^2+‖w‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖v‖-‖w‖)]

theorem trim_majorant (N : ℕ) : ∃ K : ℝ, ∀ R ≥ (1:ℝ), ∀ ξ : Space → State,
    ContDiff ℝ ∞ ξ → ∀ z : Space, datumDensity N (trim R ξ) z ≤
      K * (datumDensity N ξ z + datumDensity N (repair ξ) z) := by
  obtain ⟨C,hC,cap⟩ := taper_bound N
  refine ⟨Fintype.card (Orders N) * (2*(2^N*C)^2),?_⟩
  intro R hR ξ smooth z
  have one (i : Orders N) :
      ‖cylinderJet (List.ofFn i.2) (trim R ξ) z‖^2 ≤
      2*(2^N*C)^2 * (datumDensity N ξ z + datumDensity N (repair ξ) z) := by
    let α := List.ofFn i.2
    have hα : α.length ≤ N := by
      rw [show α = List.ofFn i.2 from rfl,List.length_ofFn]
      exact Nat.le_of_lt_succ i.1.isLt
    let u := fun y => taper R y • ξ y
    let v := fun y => edge R y • repair ξ y
    have hu : ContDiff ℝ ∞ u := (taper_smooth R).smul smooth
    have hv : ContDiff ℝ ∞ v := (edge_smooth R).smul (repair_smooth smooth)
    change ‖mixed spatialAxis α (u-v) z‖^2 ≤ _
    rw [Chain.mixed_sub spatialAxis α hu hv,Pi.sub_apply,mul_assoc,mul_add]
    exact (difference_sq _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
      (product_sq (taper_smooth R) smooth hC (fun β h x => (cap R hR β h x).1) hα z)
      (product_sq (edge_smooth R) (repair_smooth smooth) hC
        (fun β h x => (cap R hR β h x).2) hα z)) two_pos.le)
  rw [mul_assoc]
  simpa only [datumDensity,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ
      (fun i : Orders N => ‖cylinderJet (List.ofFn i.2) (trim R ξ) z‖^2)
      (2*(2^N*C)^2 * (datumDensity N ξ z + datumDensity N (repair ξ) z))
      (fun i _ => one i)

theorem trim_density_eq (N : ℕ) (hR : 0 < R) (ξ : Space → State)
    (z : Space) (hz : |z 0| < R) :
    datumDensity N (trim R ξ) z = datumDensity N ξ z := by
  have eq : trim R ξ =ᶠ[𝓝 z] ξ := by
    filter_upwards [(isOpen_lt (continuous_apply 0).abs continuous_const).mem_nhds hz] with x hx
    exact trim_eq hR ξ x hx
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun v : State => ‖v‖^2)
      (Germ.mixed_eventuallyEq spatialAxis (List.ofFn i.2) eq).self_of_nhds

theorem trim_convergence (smooth : ContDiff ℝ ∞ ξ) (loop : Periods ξ)
    (mass : IntegrableOn (datumDensity N ξ) cylinder) :
    (∀ R ≥ (1:ℝ), IntegrableOn (datumDensity N (trim R ξ)) cylinder) ∧
    Tendsto (fun R => datumEnergy N (trim R ξ)) atTop (𝓝 (datumEnergy N ξ)) := by
  obtain ⟨K,hK⟩ := trim_majorant N
  let bound := fun z => K * (datumDensity N ξ z + datumDensity N (repair ξ) z)
  have integrable : IntegrableOn bound cylinder :=
    (mass.add (repair_mass smooth loop mass)).const_mul _
  have pass (R) (hR : 1 ≤ R) : IntegrableOn (datumDensity N (trim R ξ)) cylinder :=
    (squeeze (density_cont N (trim_smooth R smooth)).continuousOn
      (fun z _ => density_pos _ _ _) integrable (fun z _ => hK R hR ξ smooth z)).1
  refine ⟨pass,?_⟩
  unfold datumEnergy
  apply tendsto_integral_filter_of_dominated_convergence bound _ _ integrable
  · refine ae_of_all _ fun z => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (|z 0|)] with R hR
    exact (trim_density_eq N ((abs_nonneg _).trans_lt hR) ξ z hR).symm
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    exact (pass R hR).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (density_pos _ _ _)]
    exact hK R hR ξ smooth z

/-- The cutoff is chosen after both the physical coverage requirement
and the desired accuracy. No derivative of order N+1 of ξ is charged. -/
theorem trim_strict (smooth : ContDiff ℝ ∞ ξ) (loop : Periods ξ)
    (div : ∀ z, datumDiv ξ z = 0) (mass : IntegrableOn (datumDensity N ξ) cylinder)
    (strict : datumEnergy N ξ < ε^(2*P)) (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : Space → State, Localized η ∧ SmallData N P ε η ∧ (∀ z, datumDiv η z = 0) ∧
      (∀ z, |z 0| ≤ D → η z = ξ z) ∧ datumEnergy N η ≤ datumEnergy N ξ + δ := by
  obtain ⟨integrable,limit⟩ := trim_convergence smooth loop mass
  have h := (limit.eventually (gt_mem_nhds (lt_min strict (lt_add_of_pos_right _ hδ)))).and
    ((eventually_gt_atTop D).and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨R,hle,hD,hR⟩ := h.exists
  have pos := zero_lt_one.trans_le hR
  exact ⟨trim R ξ,trim_localized pos smooth loop,⟨integrable R hR,(lt_min_iff.mp hle).1.le⟩,
    trim_solenoidal _ smooth loop div mass,fun z hz => trim_eq pos ξ z (hz.trans_lt hD),
    (lt_min_iff.mp hle).2.le⟩

end MHDFourCusp.MHD.CartesianEnergy.Solenoidal
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.trim_convergence
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.trim_strict

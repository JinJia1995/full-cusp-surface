import MHDFourCusp.TiltedRestart27Weak

/-!
# A common compatible mollifier for all eight components

The physical divergence constraint is in distributions. Convolving
the weak derivative identities gives exact pointwise compatibility.
The L² contraction and strong convergence refer to the same actual
closed period cell and the same mollifier at each word order.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open LocalConstruction (repoKernelCLM repoKernelCLM_contraction compactKernel_ae
  coveredKernel_pullback repoKernel_tsupport_cell)
open Cartesian (mollify mollify_ae mollify_smooth mollify_period smoothingBump kernel)
open scoped ContDiff

variable {N : ℕ} {J : Jets}

theorem margin : 0 < length/2 := half_pos length_pos

def regularize (i : ℕ) (v : Mode) : Space → State := mollify margin i (lift v)

def regularClass (i : ℕ) : Mode →L[ℝ] Mode :=
  repoKernelCLM margin i (le_refl (length/2)) (le_refl (length/2))

theorem regular_smooth (i : ℕ) (v : Mode) : ContDiff ℝ ∞ (regularize i v) :=
  mollify_smooth margin i (lift_locally v)

theorem regular_periods (i : ℕ) (v : Mode) : GraphStep.Periods (regularize i v) :=
  fun j => mollify_period margin i (ae_of_all _ (lift_periods v j))

theorem regular_repr (i : ℕ) (v : Mode) :
    lift (regularClass i v) =ᵐ[volume.restrict cylinder] regularize i v := by
  let φ := smoothingBump 2 margin i
  have eq := compactKernel_ae (kernel (n := 2) margin i) φ.continuous_normed
    φ.hasCompactSupport_normed
    (repoKernel_tsupport_cell margin i (le_refl (length/2)) (le_refl (length/2))) v
  filter_upwards [cover_measure.quasiMeasurePreserving.ae eq] with z hz
  exact hz.trans (coveredKernel_pullback _ _ z)

theorem regular_square (i : ℕ) (v : Mode) :
    MemLp (regularize i v) 2 (volume.restrict cylinder) :=
  (lift_square _).ae_eq (regular_repr i v)

theorem regular_cost (i : ℕ) (v : Mode) :
    (∫ z in cylinder, ‖regularize i v z‖^2) ≤ ‖v‖^2 := by
  have bound : ‖regularClass i v‖ ≤ ‖v‖ :=
    repoKernelCLM_contraction margin i (le_refl (length/2)) (le_refl (length/2)) v
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) bound 2)
  rw [← lift_integral]
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [regular_repr i v] with z hz
  rw [hz]

theorem strong (v : Mode) :
    Tendsto (fun i : ℕ => ∫ z in cylinder, ‖regularize i v z - lift v z‖^2)
      atTop (𝓝 0) := by
  refine Cartesian.fatou_square (fun i => regularize i v) (lift v)
    (fun i => regular_square i v) (lift_square v)
    (ae_restrict_of_ae (mollify_ae margin (lift_locally v))) ?_
  intro δ hδ
  rw [lift_integral]
  exact Eventually.of_forall fun i => (regular_cost i v).trans (le_add_of_nonneg_right hδ.le)

theorem strong_class (v : Mode) : Tendsto (fun i => regularClass i v) atTop (𝓝 v) := by
  have eq (i : ℕ) : ‖regularClass i v-v‖^2 =
      ∫ z in cylinder, ‖regularize i v z-lift v z‖^2 := by
    rw [← lift_integral]
    apply integral_congr_ae
    filter_upwards [lift_sub (regularClass i v) v,regular_repr i v] with z hz h
    rw [hz,Pi.sub_apply,h]
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (strong v).sqrt
  simpa only [← eq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using h

theorem Weak.mixed (h : Weak N J) (i : ℕ) {α : List (Fin 3)} (hα : α.length ≤ N) :
    cylinderJet α (regularize i (J [])) = regularize i (J α) := by
  induction α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α j ih =>
    have hl : α.length < N := by simp at hα; omega
    rw [cylinderJet,Embedding.mixed_append,show Chain.mixed spatialAxis α
      (regularize i (J [])) = _ from ih hl.le]
    funext z
    exact (h α hl j).convolve (lift_locally _) (lift_locally _) (kernel margin i)
      (smoothingBump 2 margin i).contDiff_normed
      (smoothingBump 2 margin i).hasCompactSupport_normed z

theorem Weak.divergence (h : Weak N J) (hN : 1 ≤ N) (zero : Solenoidal J) (i : ℕ) :
    ∀ x, Divergence.datumDiv (regularize i (J [])) x = 0 := by
  intro x
  let φ := smoothingBump 2 margin i
  let v := fun j : Fin 3 => J [j]
  let F := fun (j : Fin 3) (y : Space) => kernel margin i y • lift (v j) (x-y)
  have int (j : Fin 3) : Integrable (F j) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.continuous_normed (lift_locally (v j)) x
  have eq (j : Fin 3) :
      fderiv ℝ (regularize i (J [])) x (Pi.single j 1) (mag j) =
        ∫ y, coord (mag j) (F j y) := by
    change coord (mag j) (cylinderJet [j] (regularize i (J [])) x) = _
    rw [h.mixed i (show [j].length ≤ N from hN),(coord (mag j)).integral_comp_comm (int j)]
    rfl
  simp only [Divergence.datumDiv,eq]
  rw [← integral_finset_sum _ (fun j _ => (coord (mag j)).integrable_comp (int j))]
  apply integral_eq_zero_of_ae
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae zero] with y hy
  simp only [F,v,map_smul,smul_eq_mul,coord_apply,← Finset.mul_sum]
  exact mul_eq_zero_of_right _ hy

theorem Weak.data (h : Weak N J) (i : ℕ) :
    IntegrableOn (datumDensity N (regularize i (J []))) cylinder ∧
      datumEnergy N (regularize i (J [])) ≤ sizeSq N J := by
  let f := fun (k : Orders N) (z : Space) =>
    ‖cylinderJet (List.ofFn k.2) (regularize i (J [])) z‖^2
  have le (k : Orders N) : (List.ofFn k.2).length ≤ N := by
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ k.1.isLt
  have hi (k : Orders N) (_ : k ∈ (Finset.univ : Finset (Orders N))) :
      Integrable (f k) (volume.restrict cylinder) := by
    unfold f
    rw [h.mixed i (le k)]
    exact (regular_square i _).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  refine ⟨integrable_finset_sum _ hi,?_⟩
  change (∫ z in cylinder, ∑ k, f k z) ≤ _
  rw [integral_finset_sum _ hi]
  refine Finset.sum_le_sum ?_
  intro k _
  unfold f
  rw [h.mixed i (le k)]
  exact regular_cost i _

theorem Weak.approximate (h : Weak N J) (hN : 1 ≤ N) (zero : Solenoidal J)
    {A : ℝ} (size : sizeSq N J < A) :
    ∃ f : ℕ → Space → State,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ GraphStep.Periods (f i) ∧
        (∀ x, Divergence.datumDiv (f i) x = 0) ∧
        IntegrableOn (datumDensity N (f i)) cylinder ∧ datumEnergy N (f i) < A) ∧
      ∀ α : List (Fin 3), α.length ≤ N →
        Tendsto (fun i => ∫ z in cylinder, ‖cylinderJet α (f i) z-lift (J α) z‖^2)
          atTop (𝓝 0) := by
  refine ⟨fun i => regularize i (J []),fun i => ⟨regular_smooth i _,regular_periods i _,
    h.divergence hN zero i,(h.data i).1,(h.data i).2.trans_lt size⟩,?_⟩
  intro α hα
  simp only [h.mixed _ hα]
  exact strong _

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.Weak.approximate
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.strong_class

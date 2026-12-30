import MHDFourCusp.TiltedMovingClosed
import MHDFourCusp.TiltedRestart27Diagonal

/-!
# Compactness on a common flattened incoming strip

The position is anchored separately on each transverse line at its
actual contact. Thus the physical abscissa may have a leading term
of order one over the amplitude, and the transverse cover need not
be compact. The derivative of the packed state may have its final
bound only in the open strip.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X)
open CartesianEnergy.FiniteLimit (value dense_diagonal within_lipschitz)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r τ B C : ℝ}

theorem convex_closed (a b τ : ℝ) : Convex ℝ (closedStrip a b τ) :=
  (convex_Ioc _ _).prod
    ((convex_Ioo a b).linear_preimage (LinearMap.snd ℝ Angles ℝ))

theorem strip_compactness {f : ℕ → X → E}
    (hc : 0 ≤ C)
    (reg : ∀ j, ContDiffOn ℝ 11 (f j) (closedStrip (-r) r τ))
    (cost : ∀ j y, y ∈ closedStrip (-r) r τ → ∀ n ≤ 11,
      ‖iteratedFDerivWithin ℝ n (f j) (closedStrip (-r) r τ) y‖ ≤ C) :
    let W := closedStrip (-r) r τ
    ContDiffOn ℝ 10 (value f) W ∧
    ∀ y ∈ W, ∀ p : ℕ → X, Tendsto p CartesianEnergy.FiniteLimit.along (𝓝[W] y) →
      Tendsto (fun j => f j (p j)) CartesianEnergy.FiniteLimit.along (𝓝 (value f y)) ∧
      ∀ n ≤ 10, Tendsto (fun j => iteratedFDerivWithin ℝ n (f j) W (p j))
        CartesianEnergy.FiniteLimit.along (𝓝 (iteratedFDerivWithin ℝ n (value f) W y)) := by
  intro W
  exact dense_diagonal 10 f (convex_closed (-r) r τ) (unique_closed (-r) r τ)
    (Subset.refl W) subset_closure (convex_closed (-r) r τ) (unique_closed (-r) r τ) hc
    (fun j => (reg j).of_le (by decide)) (fun j y hy n hn => cost j y hy n (by omega)) reg cost

theorem strip_derivatives {f : ℕ → X → E}
    (hc : 0 ≤ C)
    (reg : ∀ j, ContDiffOn ℝ 10 (f j) (closedStrip (-r) r τ))
    (inner : ∀ j, ContDiffOn ℝ 11 (f j) (openStrip (-r) r τ))
    (cost : ∀ j y, y ∈ closedStrip (-r) r τ → ∀ n ≤ 10,
      ‖iteratedFDerivWithin ℝ n (f j) (closedStrip (-r) r τ) y‖ ≤ C)
    (high : ∀ j y, y ∈ openStrip (-r) r τ → ∀ n ≤ 11,
      ‖iteratedFDeriv ℝ n (f j) y‖ ≤ C) :
    let W := closedStrip (-r) r τ
    ContDiffOn ℝ 10 (value f) W ∧
    ∀ y ∈ W, ∀ p : ℕ → X, Tendsto p CartesianEnergy.FiniteLimit.along (𝓝[W] y) →
      Tendsto (fun j => f j (p j)) CartesianEnergy.FiniteLimit.along (𝓝 (value f y)) ∧
      ∀ n ≤ 10, Tendsto (fun j => iteratedFDerivWithin ℝ n (f j) W (p j))
        CartesianEnergy.FiniteLimit.along (𝓝 (iteratedFDerivWithin ℝ n (value f) W y)) := by
  intro W
  have ho : IsOpen (openStrip (-r) r τ) := isOpen_Ioo.prod (open_slab _ _)
  have dense : W ⊆ closure (openStrip (-r) r τ) :=
    fun y hy => mem_closure_of_tendsto (down_limit y) (down_open hy)
  refine dense_diagonal 10 f (convex_closed (-r) r τ) (unique_closed (-r) r τ)
    (open_sub_closed _ _ _) dense (convex_open _ _ _) ho.uniqueDiffOn hc reg cost inner ?_
  intro j y hy n hn
  rw [iteratedFDerivWithin_of_isOpen n ho hy]
  exact high j y hy n hn

theorem anchored_position {f : X → ℝ}
    (hc : 0 ≤ C) (hτ : 0 < τ)
    (reg : ContDiffOn ℝ 11 f (closedStrip (-r) r τ))
    (cost : ∀ y ∈ closedStrip (-r) r τ, ∀ n ≤ 11, 1 ≤ n →
      ‖iteratedFDerivWithin ℝ n f (closedStrip (-r) r τ) y‖ ≤ C)
    (anchor : ∀ z : Angles, ∃ b ∈ Ioo (-r) r, |f (0,z,b)| ≤ B) :
    ∀ y ∈ closedStrip (-r) r τ, ∀ n ≤ 11,
      ‖iteratedFDerivWithin ℝ n f (closedStrip (-r) r τ) y‖ ≤ max C (B+C*(τ+2*r)) := by
  intro y hy n hn
  cases n with
  | succ n => exact (cost _ hy _ hn (by omega)).trans (le_max_left _ _)
  | zero =>
    obtain ⟨b,hb,size⟩ := anchor y.2.1
    let p := ((0:ℝ),y.2.1,b)
    have hp : p ∈ closedStrip (-r) r τ := ⟨⟨neg_lt_zero.mpr hτ,le_rfl⟩,hb⟩
    have near : ‖y-p‖ ≤ τ+2*r := by
      have t : y.1 ∈ Ioc (-τ) 0 := hy.1
      have a : y.2.2 ∈ Ioo (-r) r := hy.2
      simp only [p,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,
        Real.norm_eq_abs,max_le_iff,abs_le]
      exact ⟨⟨by linarith only [t.1,hb.1,hb.2],by linarith only [t.2,hτ,hb.1,hb.2]⟩,
        by linarith only [hτ,hb.1,hb.2],
        ⟨by linarith only [hτ,a.1,hb.2],by linarith only [hτ,a.2,hb.1]⟩⟩
    have dist := within_lipschitz (convex_closed (-r) r τ) (unique_closed (-r) r τ)
      (reg.of_le (by decide)) (fun v hv => cost v hv 1 (by decide) le_rfl) hp hy
    rw [norm_iteratedFDerivWithin_zero]
    apply le_trans _ (le_max_right _ _)
    calc
      ‖f y‖ = ‖f p+(f y-f p)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖f p‖ + ‖f y-f p‖ := norm_add_le _ _
      _ ≤ B+C*(τ+2*r) := add_le_add (by rw [Real.norm_eq_abs]; exact size)
        (dist.trans (mul_le_mul_of_nonneg_left near hc))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof.strip_compactness
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof.strip_derivatives
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof.anchored_position

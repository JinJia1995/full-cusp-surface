import MHDFourCusp.TiltedRestart27InnerWeights

/-!
# Limiting slice on the inner half of a pressure strip

A label that minimizes on the original closed cell lies in the
interior of the common pressure strip. The moving evaluation of
the spacing identifies it as a minimizer of the true limiting
spacing, and the corresponding physical abscissa is tracked as well.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open Tube (Labels Minimizes Slice)
variable {r c C ε T t L : ℝ} {a ρ B m η : ℕ → ℝ}
  {J φ : ℕ → ℝ → ℝ} {F Φ : ℝ → ℝ}

theorem slice_limit (hr : 0 < r) (hc : 0 < c) (hC : 0 < C) (he : 0 < ε)
    (ht : t < T) (hL : |L| ≤ r/8) (labels : Tendsto B along (𝓝 L))
    (times : Tendsto a along (𝓝 T)) (sf : ContinuousOn F (Labels (r/2)))
    (data : ∀ᶠ j in along, |m j| ≤ r/4 ∧ r ≤ ρ j ∧
      Slice (J j) (ρ j) c C (ε*(a j-t)) (B j) ∧ Minimizes (J j) (ρ j) (m j))
    (diag : ∀ y ∈ Labels (r/2), ∀ v : ℕ → ℝ, Tendsto v along (𝓝[Labels (r/2)] y) →
      Tendsto (fun j => J j (v j)) along (𝓝 (F y)) ∧
      Tendsto (fun j => φ j (v j)) along (𝓝 (Φ y))) :
    let M := limUnder along m
    |M| ≤ r/4 ∧ Slice F (r/2) c C (ε*(T-t)) L ∧ Minimizes F (r/2) M ∧
      Tendsto m along (𝓝 M) ∧ Tendsto (fun j => φ j (m j)) along (𝓝 (Φ M)) := by
  intro M
  have stay : ∀ᶠ j in along, m j ∈ Labels (r/2) :=
    data.mono fun j hj => abs_le.mp (hj.1.trans (by linarith only [hr]))
  have moving : Tendsto m along (𝓝 M) :=
    bounded (fun j (_ : ℝ) => m j) 0 (C := r/4)
      (data.mono fun j hj => by rw [Real.norm_eq_abs]; exact hj.1)
  have bound : |M| ≤ r/4 := le_of_tendsto moving.abs (data.mono fun j hj => hj.1)
  have inside : M ∈ Labels (r/2) := abs_le.mp (bound.trans (by linarith only [hr]))
  obtain ⟨jm,xm⟩ := diag M inside m (tendsto_nhdsWithin_iff.mpr ⟨moving,stay⟩)
  have fixed (y) (hy : y ∈ Labels (r/2)) : Tendsto (fun j => J j y) along (𝓝 (F y)) :=
    (diag y hy (fun _ => y) (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds,Eventually.of_forall fun _ => hy⟩)).1
  have mem {j : ℕ} (jwide : r ≤ ρ j) {y : ℝ} (hy : y ∈ Labels (r/2)) : y ∈ Labels (ρ j) :=
    ⟨by linarith only [hy.1,hr,jwide],by linarith only [hy.2,hr,jwide]⟩
  refine ⟨bound,⟨half_pos hr,hc,hC,(mul_pos he (sub_pos.mpr ht)).le,by linarith only [hL],sf,?_⟩,
    ⟨inside,?_⟩,moving,xm⟩
  · intro y hy
    have part := ((times.sub_const t).const_mul ε).add ((labels.const_sub y).pow 2)
    exact ⟨le_of_tendsto_of_tendsto (part.const_mul c) (fixed y hy)
      (data.mono fun j hj => (hj.2.2.1.bounds y (mem hj.2.1 hy)).1),
      le_of_tendsto_of_tendsto (fixed y hy) (part.const_mul C)
        (data.mono fun j hj => (hj.2.2.1.bounds y (mem hj.2.1 hy)).2)⟩
  intro y hy
  exact le_of_tendsto_of_tendsto jm (fixed y hy)
    (data.mono fun j hj => hj.2.2.2.2 y (mem hj.2.1 hy))

theorem label_limit {m : ℝ → ℝ} {δ : ℝ} {f : ℝ → ℝ → ℝ} (hδ : 0 < δ)
    (data : ∀ t ∈ Ioo (T-δ) T, Slice (f t) r c C (ε*(T-t)) L ∧ Minimizes (f t) r (m t)) :
    Tendsto m (𝓝[<] T) (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have gap : Tendsto (fun t => C/c*(ε*(T-t))) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self,mul_zero] using
      (((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] T ≤ 𝓝 T)).const_sub T).const_mul ε).const_mul (C/c)
  have cost : Tendsto (fun t => Real.sqrt (C/c*(ε*(T-t)))) (𝓝[<] T) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using gap.sqrt
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ cost
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self T hδ)] with t ht
  obtain ⟨sl,mv⟩ := data t ht
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sl.shift mv)

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.slice_limit
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.label_limit

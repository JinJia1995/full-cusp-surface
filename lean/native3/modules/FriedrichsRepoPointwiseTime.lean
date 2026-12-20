import FriedrichsActualSourceValue
import FriedrichsIntegratedSource
import FriedrichsKernelEval
import FriedrichsSmoothRepresentative

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ContDiff NNReal
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Apply point evaluation only after the outer convolution. The
pointwise time derivative is then the same smoothed source as in L². -/
theorem repo_actual_pointwise_time
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume) (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j x, ‖A j x‖ ≤ K j)
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (U : ℝ → L2Cylinder p q E) (u : ℝ → Cylinder3 p q → E)
    {τ : ℝ} (hτ : 0 < τ)
    (hU : ∀ t ∈ Ioo (-τ) τ, HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t)
    (hu : ∀ t ∈ Ioo (-τ) τ, ContDiff ℝ ∞ (u t ∘ cover3))
    (hue : ∀ t ∈ Ioo (-τ) τ, (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] u t) :
    ∀ t ∈ Ioo (-τ) τ, ∀ x, HasDerivAt (fun s => u s x)
      (-coveredKernel (Cusp.Cartesian.kernel hr i) (repoTransportSource hr i f A (U t)) x) t := by
  let z := Ioo (-τ) τ
  have hz : IsOpen z := isOpen_Ioo
  have h0 : (0:ℝ) ∈ z := ⟨neg_lt_zero.mpr hτ,hτ⟩
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let ker := Cusp.Cartesian.smoothingBump 2 hr i
  have hk : ContDiff ℝ ∞ k := ker.contDiff_normed
  have hc : HasCompactSupport k := ker.hasCompactSupport_normed
  have hs := repoKernel_tsupport_cell hr i hp hq
  have hz' : ∀ y ∉ kernelCell p q, k y = 0 :=
    fun y hy => image_eq_zero_of_nmem_tsupport (fun h => hy (hs h))
  obtain ⟨Q,_,hQ⟩ := approximateRhs_integrated_source k hk.continuous hc hs
    f hf A K L hA hK (fun j => repoDerivativeCLM hr i hp hq (ax j)) b hz (convex_Ioo _ _) h0 U hU
  let v (t : ℝ) (x : Cylinder3 p q) := u 0 x - coveredKernel k (Q t) x
  have hv (t : ℝ) (ht : t ∈ z) : u t = v t := by
    apply eq_of_smooth_cylinder_ae _ _ (hu t ht)
    · exact (hu 0 h0).sub (coveredKernel_contDiff hc hk (Lp.memLp (Q t)))
    · refine (hue t ht).symm.trans ?_
      rw [(hQ t ht).2]
      filter_upwards [Lp.coeFn_sub (U 0) (compactKernelCLM k hk.continuous hc hs (Q t)),
        hue 0 h0,compactKernel_ae k hk.continuous hc hs (Q t)] with x h₁ h₂ h₃
      rw [h₁,Pi.sub_apply,h₂,h₃]
  intro t ht x
  let G := ∑ j : Fin 3, repoApproximateTerm hr i hp hq f hf A K L hA hK b j (U t)
  have hG := coveredKernel_congr k hz' _ _ (repoTransportSource_ae hr i hp hq f hf A K L hA hK b hfs hb (U t)) x
  have hd := (hasDerivAt_const t (u 0 x)).sub
    ((compactKernelEval k hk.continuous hc hs x).hasFDerivAt.comp_hasDerivAt t (hQ t ht).1)
  change HasDerivAt (fun t => v t x) (0-compactKernelEval k hk.continuous hc hs x G) t at hd
  rw [zero_sub,compactKernelEval_apply,hG] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hz.mem_nhds ht) (fun t ht => congrFun (hv t ht) x))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_actual_pointwise_time

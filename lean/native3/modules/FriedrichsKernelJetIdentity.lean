import FriedrichsSmoothJetCommute
import FriedrichsCylinderSection

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff ENNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- For smooth input with an L² jet, the differentiated kernel on the
base L² class equals the original kernel on the actual jet class. -/
theorem mixedKernelCLM_on_smooth_jet
    (k : Point 2 → ℝ) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ kernelCell p q)
    (u : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (m : ℕ) (hJ : ∀ α, α.length ≤ m → MemLp (cylinderJet ax α u) 2 volume)
    (α : List (Fin 3)) (hα : α.length ≤ m) :
    mixedKernelCLM k hk hc hs α ((hJ [] (by simp)).toLp (cylinderJet ax [] u)) =
      compactKernelCLM k hk.continuous hc hs ((hJ α hα).toLp (cylinderJet ax α u)) := by
  let J := fun a => cylinderJet ax a u
  let g₀ := (hJ [] (by simp)).toLp (J [])
  let gα := (hJ α hα).toLp (J α)
  have hs' : ∀ z ∉ kernelCell p q, k z = 0 := fun z hz =>
    image_eq_zero_of_nmem_tsupport (fun h => hz (hs h))
  have h0 : coveredKernel k g₀ = coveredKernel k (J []) := by
    funext x
    exact coveredKernel_congr k hs' _ _ (hJ [] (by simp)).coeFn_toLp x
  have hα' : coveredKernel k gα = coveredKernel k (J α) := by
    funext x
    exact coveredKernel_congr k hs' _ _ (hJ α hα).coeFn_toLp x
  have he := coveredKernel_commute_smooth_jets k hk hc u hu J m hJ
    (fun β _ x => cylinderJet_cover3 ax β u x) α hα
  rw [← h0, ← hα', coveredKernel_mixed k hk hc g₀ (Lp.memLp g₀)] at he
  have he' (x : Cylinder3 p q) :
      coveredKernel (mixed ax α k) g₀ x = coveredKernel k gα x := by
    simpa only [Function.comp_apply, cover3_cylinderSection] using congrFun he (cylinderSection x)
  apply Lp.ext
  filter_upwards [mixedKernelCLM_ae k hk hc hs α g₀, compactKernel_ae k hk.continuous hc hs gα]
    with x hx hy
  exact hx.trans ((he' x).trans hy.symm)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.mixedKernelCLM_on_smooth_jet

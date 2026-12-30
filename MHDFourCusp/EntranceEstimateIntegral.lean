import MHDFourCusp.EntranceEstimateCriterion
import MHDFourCusp.PressureIntegrated

/-!
# A spacetime estimate on an actual pressure cell

The product bound can be tested with the ordinary state jets through
order n−2. The collar needs order n. Keeping these two inputs distinct
prevents using the top interior derivative to estimate itself.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}
open MHD.PressureWord.Hierarchy (energy augmented direct sliceSup damping)
open MHD.PressureWord.Closing (Constants)
open MHD.PressureEnergy (event)
open MHD.PressureWord.Top (μ)
variable {n n₀ : ℕ} {A₀ G₀ Y₀ Z₀ E I X Y Z O J S₀ : ℝ}


def Interior (B : Box) (f : PressureRows.Chart) (n : ℕ) (S : ℝ) :=
  B.On (fun z => ∀ α : PressureWord.Word, 0 < α.length → α.length + 2 ≤ n →
    ‖PressureWord.jet α (state f) z‖ ≤ S)

theorem Interior.products {s : ℝ} {f : PressureRows.Chart} (hi : Interior B f n S)
    (hn : 16 ≤ n) (hs : 1 ≤ S) (htime : s ∈ Icc B.start B.stop) (ht : 0 < μ B f s) (hu : μ B f s ≤ 1) :
    sliceSup B f n S s := by
  intro z hz
  refine ⟨hs,?_,?_⟩
  · intro α hp h₁ _
    have h₂ : α.length < 14 := h₁
    exact hi s htime z hz α hp (by omega)
  · intro α h₁ h₂
    have h₀ : 14 ≤ α.length := h₁
    have hl : 0 ≤ Products.highLoss α :=
      add_nonneg (add_nonneg (Weights.b_nonneg _ _ _) (by norm_num)) (by norm_num)
    have hw : 1 ≤ μ B f s ^ (-Products.highLoss α) := by
      rw [← Real.rpow_zero (μ B f s)]
      exact Real.rpow_le_rpow_of_exponent_ge ht hu (neg_nonpos.mpr hl)
    exact (hi s htime z hz α (by omega) h₂).trans
      (le_mul_of_one_le_right (zero_le_one.trans hs) hw)

theorem interior_finite {f : PressureRows.Chart} (h : PressureWord.Strip B f id) (n : ℕ) :
    ∃ S ≥ (1:ℝ), Interior B f n S := by
  obtain ⟨A,_,hb⟩ := finite_slice h (n-2)
  refine ⟨max 1 A,le_max_left _ _,fun s hs z hz α ha hα => ?_⟩
  have hh : α ∈ Hierarchy.positive (n-2) :=
    (Hierarchy.mem_positive (by omega : 0 < n-2)).mpr ⟨ha,by omega⟩
  exact (hb s hs α hh z hz).1.trans (le_max_right _ _)


namespace Plan
variable (p : Plan i ε ρ δ L κ M A₀ G₀ Y₀ Z₀ S n)


def Integrated (B : Box) (f : PressureRows.Chart) (A : ℝ) :=
  ∃ ψ, LowerMatrix.Profile ψ p.width ∧
    Closing.SpaceTime B f ψ p.height (fraction i*ε) (fraction i*ε) n
      (p.price (p.floor*ε^4) p.height) (p.boundary B A)

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
  (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hδ : 0 < δ) (hχ : B.χ = cutoff δ)
  (m : Incoming q ρ δ L κ M K H A₀ G₀ Y₀ Z₀ n₀ B u w)
include h g hg hd hf hδ hχ m


theorem integrated (ha : Edge B (chart u w ρ) δ n A)
    (hi : Interior B (chart u w ρ) n S) : p.Integrated B (chart u w ρ) A := by
  obtain ⟨ψ,hψ,hT,hb,hr⟩ := p.design.prepare m.energy.top m.energy.low
    p.k.first.large p.recovery.test.metric h.time.pos h.time.small le_rfl p.floor_pos
      (label_exterior h g hg hd hf p.design.width)
  have hc := entrance_collar h g hg hd hf hδ hχ ha
  refine ⟨ψ,hψ,?_⟩
  exact Closing.Constants.integrated (q := chart u w ρ) p.k p.recovery hT hb
    m.toCell.small m.ends (mul_pos (fraction_pos i) h.time.pos)
    (mul_pos p.floor_pos (pow_pos h.time.pos _)) (div_pos p.design.strength h.time.pos).le hr
    hc (fun s hs => hi.products p.k.order p.k.products (Ico_subset_Icc_self hs)
      (hT.clock.pos s (Ico_subset_Icc_self hs)) (hT.mu_le_one (Ico_subset_Icc_self hs)))

end Plan
end MHDFourCusp.Terminal.EntranceCell
end

import MHDFourCusp.FirstLimitPatches
import MHDFourCusp.FirstLimitExterior
import MHDFourCusp.TiltedRestart27CapDomain

/-!
# Including the whole ledge in the greatest development

The early comparison, the exterior disks and the restarted core use
the same sequence of Cauchy data and the same ultrafilter. The ball
in state space is also common to all three pieces.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary Family
open FullCover (Angles)
open PressureRows (Chart label)
open PressureWord (jet)
open PressureWord.Top.Joint.Fiber (Budget coreWidth coreWidth_pos atLabel CenteredPencil Source)
open PressureWord.Top.Joint.Collar (fixedEigen)
open MHDFourCusp.Cauchy (TorusPeriodic Admissible)
open MHDFourCusp.Cauchy.FirstLimit (ledge)
open scoped ContDiff

theorem limit_caps (w : Budget) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {N : ℕ} (hN : 21 ≤ N) {r₀ c₀ : ℝ} (hr : 0 < r₀) (ball : Ball c₀) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ {D C V U τ a x}, Ready ε 1 D r₀ C V U τ a x →
    ∀ {B m L F : ℝ} {n p q : ℕ}, ε^q/2+L*ε ≤ c₀ → 0 ≤ L →
      Reference N ε B m L n V U τ x → (∀ y, 2*ε^50 < V y) →
    ∀ {η : Space → State} {ξ : ℕ → Space → State}
      {d : ∀ j, Development (perturbedProblem ε (ξ j))}
      {v : Development (perturbedProblem ε η)},
      (∀ j, (ContDiff ℝ ∞ (ξ j) ∧ GraphStep.Periods (ξ j)) ∧ SmallData N P ε (ξ j) ∧
        (∀ z, Divergence.datumDiv (ξ j) z = 0) ∧ Arrival N q F p V U (d j)) →
      (∀ z, Divergence.datumDiv η z = 0) → Greatest v →
      (∀ z ∈ lowerDomain V ε, v.sol z ∈ Metric.closedBall rest c₀ ∧
        Tendsto (fun j => (d j).sol z) along (𝓝 (v.sol z))) →
    ∀ {t : ℝ} {T X : Angles → ℝ} {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point},
      let i := rightFast
      let t₀ := τ i-ε^50
      0 < t₀ → t₀ < t → t ≤ t₀+2*ε^50 → (∀ y, t ≤ T y) →
      TorusPeriodic T → (∀ j y, X (Terminal.turn j y) = X y) →
      (∀ y z, T y-T z ≤ 9/16*dist y z) →
      (∀ j, ∃ (q₀ : Chart) (l b : Strip.Point 2) (r κ c A : ℝ),
        0 < r ∧ l 0 = -r ∧ b 0 = r ∧
        (∀ z : Fin 2, l z.succ = 0) ∧ (∀ z : Fin 2, b z.succ = 2*Real.pi) ∧
        Source (d j) q₀ t₀ ε c k A l b ∧ q₀.e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc l b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) ∧
        Nonempty (CenteredPencil (d j) q₀ t₀ i ε κ w l b (S j) (Y j)) ∧
        (∀ y z, |label (Y j y)-label (Y j z)| ≤ ‖y-z‖) ∧
        (∀ y z, |S j y-S j z| ≤ ‖y-z‖)) →
      (∀ y, Tendsto (fun j => t₀+S j y) along (𝓝 (T y))) →
      (∀ y, |X y-x i| ≤ ε^24) →
      (∀ y, Tendsto (fun j => label (Y j y)) along (𝓝 (X y))) →
      ∀ δ > (0:ℝ), ∃ h > (0:ℝ), let W := ledge T X t δ h
        Admissible W ∧ MHDFourCusp.Cauchy.under W ⊆ v.dom ∧ ∀ z ∈ MHDFourCusp.Cauchy.under W,
          MaterialPath.physicalDiv v z = 0 ∧ v.sol z ∈ Metric.closedBall rest c₀ ∧
          Tendsto (fun j => (d j).sol z) along (𝓝 (v.sol z)) ∧
          (0 < clock z → ContDiffAt ℝ 5 v.sol z ∧
            Tendsto (fun j => fderiv ℝ (d j).sol z) along (𝓝 (fderiv ℝ v.sol z)) ∧
            ∀ α : PressureWord.Word, α.length ≤ 5 →
              Tendsto (fun j => jet α (d j).sol z) along (𝓝 (jet α v.sol z))) := by
  let R := coreWidth rightFast k w.Δ
  have hR : 0 < R := coreWidth_pos rightFast hk w.hΔ
  have hW : 0 < R/4 := by positivity
  obtain ⟨P,hP,far⟩ := flat_and_exterior hN hr ball hW
  have shift : ∀ᶠ e in 𝓝 (0:ℝ), e^18 < R/4 :=
    (show ContinuousAt (fun e : ℝ => e^18) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hW)
  refine ⟨P,hP,?_⟩
  filter_upwards [far,w.core_patches rightFast hk M ball,shift.filter_mono nhdsWithin_le_nhds,
    Ioc_mem_nhdsGT zero_lt_one] with ε outside core small he D C V U τ a x ready
      B m L F n p q hc hL ref floor η ξ d v arr zero vg old t T X S Y i t₀
      start ht top first per repeatX lip pencils times close positions δ hδ
  have price (y z) : |X y-X z| ≤ ‖y-z‖ := by
    refine le_of_tendsto ((positions y).sub (positions z)).abs (Eventually.of_forall fun j => ?_)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pr,_⟩ := pencils j
    exact pr y z
  have move (y) : |X y-x i| ≤ R*ε^6/4 := by
    have adj := mul_le_mul_of_nonneg_right small.le (pow_nonneg he.1.le 6)
    rw [← pow_add,div_mul_eq_mul_div] at adj
    exact (close y).trans adj
  have great (j) := (arr j).2.2.2.greatest
  obtain ⟨h,hh,cut,patch⟩ := core start ht great first move pencils times positions δ hδ
  have roof := MHDFourCusp.Cauchy.FirstLimit.admissible per repeatX lip price (start.trans ht) δ hh
  refine ⟨h,hh,roof,?_⟩
  apply cap_include_order (K := 5) (by decide) (by decide) ready he.2 ball hc hL ref (by omega)
    (fun j => (arr j).2.2.2) zero vg old roof
  intro z hz late
  have low : 0 < clock z := by
    change V (axis z)-ε^50/2 ≤ clock z at late
    linarith only [floor (axis z),late,pow_pos he.1 50]
  have high : clock z < t₀+3*ε^50 := by
    have cap : clock z < t+h := hz.2.trans_le (add_le_add_left (min_le_left _ _) t)
    linarith only [cap,top,cut]
  by_cases loc : clock z < t₀+ε^50/2 ∨ R/4*ε^6 ≤ |axis z-x i|
  · obtain ⟨ρ,hρ,H,hH,jets⟩ := outside ready ξ d (fun j =>
      ⟨(arr j).1,(arr j).2.1,(arr j).2.2.1,great j⟩) z low high loc
    refine ⟨ρ,hρ,H,hH,Eventually.of_forall fun j y hy => ?_⟩
    obtain ⟨mem,sm,val,est⟩ := jets j y hy
    exact ⟨mem,sm,val,fun α n => est α (by omega)⟩
  push_neg at loc
  have live : t₀ < clock z := (lt_add_of_pos_right _ (half_pos (pow_pos he.1 50))).trans_le loc.1
  have width : |axis z-x i| < R*ε^6/4 := by rw [← div_mul_eq_mul_div]; exact loc.2
  exact patch z width live hz.2

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.limit_caps

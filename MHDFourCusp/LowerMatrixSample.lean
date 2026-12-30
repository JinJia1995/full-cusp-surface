import MHDFourCusp.LowerMatrixEntrance
import MHDFourCusp.LowerMatrixUniform
import MHDFourCusp.EntranceCellUniform

/-!
# Compact range and gradient tests in the two pressure normalizations

The incoming chart uses a pressure row divided by ε. At fixed
state the coefficient estimates for the speed shift are uniform
on the residual variables divided by ε. Here we verify that
both sets of variables obey the same compact range test.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord (state)
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}

variable {E D₁ : ℝ}

namespace Sample
local notation "Σ₀" => Sample i ρ L E
local notation "𝓕" => incoming i ρ L E

theorem along_normalized (k : PressureWord.Index) :
    Along 𝓕 target (e k) (fun c : Σ₀ => PressureWord.LowerMatrix.normalized c.ε ∘ state c.f) :=
  (along_packed k).fst.prod ((along_packed k).snd.fst.prod (along_res k))

theorem normalized_gradients :
    ∃ A > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ c : Σ₀, c.ε = ε →
      ∀ j, ‖PressureWord.gradient (PressureWord.LowerMatrix.normalized ε ∘ state c.f)
        c.target j‖ ≤ A := by
  have hv : Uniform 𝓕 (fun c : Σ₀ => PressureWord.gradient
      (PressureWord.LowerMatrix.normalized c.ε ∘ state c.f) c.target) :=
    Uniform.pi (fun k => (along_normalized k).der)
  obtain ⟨A,hA,s,hs,hv⟩ := hv
  refine ⟨A,hA,?_⟩
  filter_upwards [hs] with ε hε c hc j
  rw [← hc]
  exact (norm_le_pi_norm _ j).trans (hv (show c.ε ∈ s by rw [hc]; exact hε))

end Sample

open MHD.PressureWord.LowerMatrix (normalized Normalized)

theorem AtPoint.normal {z : Space 2} (hp : AtPoint q ρ L κ M u w z)
    (hq : 54 ≤ q) (he : 0 < ε) (hu : ε ≤ 1)
    (hL : 0 < L) (hM : 0 < M) (hj : (chart u w ρ).J z ≤ 1) :
    normalized ε (state (chart u w ρ) z) ∈ rangeSet κ (stateBound i ρ L κ M) := by
  refine ⟨Metric.mem_closedBall.mpr ?_,hp.close⟩
  rw [dist_zero_right]
  refine packed_bound hp.close hp.smooth.valid.positive hj ?_
  change ‖ε⁻¹ • (state (chart u w ρ) z).2.2‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos he,inv_mul_le_iff₀ he,mul_comm]
  refine (hp.residual hq).trans (mul_le_mul_of_nonneg_left ?_
    (add_pos hL (residualCost_pos i ρ hM)).le)
  simpa using pow_le_pow_of_le_one he.le hu (show 1 ≤ 3 by decide)

structure Tested (i : Family) (ρ L E ε A G D₁ : ℝ) : Prop extends Size i ρ L E ε A G where
  pos : 0 < D₁
  gradients : ∀ c : Sample i ρ L E, c.ε = ε →
    ∀ j, ‖PressureWord.gradient (normalized ε ∘ state c.f) c.target j‖ ≤ D₁

theorem tested (i : Family) (ρ L E : ℝ) :
    ∃ A G D₁ : ℝ, 0 < A ∧ 0 < G ∧ 0 < D₁ ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), Tested i ρ L E ε A G D₁ := by
  obtain ⟨A,G,hA,hG,hs⟩ := sizes i ρ L E
  obtain ⟨D₁,hD,hd⟩ := Sample.normalized_gradients (i := i) (ρ := ρ) (L := L) (E := E)
  refine ⟨A,G,D₁,hA,hG,hD,?_⟩
  filter_upwards [hs,hd] with ε hs' hd' using ⟨hs',hD,hd'⟩

theorem Tested.normalize (hs : Tested i ρ L E ε A G D₁)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hq : 260 ≤ q) (hE : ∃ Z, Regional.Control ε Z E)
    (hflat : L*ε < (fixedSelection i).r) (hM : 0 < M)
    (hw : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (c : Cell q ρ L κ M K B u w) :
    Normalized B (chart u w ρ) (rangeSet κ (stateBound i ρ L κ M)) D₁ ε := by
  intro s ht z hz
  have hp := c.points s ht z hz
  have hj := c.clock.upper s ht z hz
  refine ⟨in_range hp.close (hp.bound (by omega) hj),
    hp.normal (by omega) h.time.pos h.time.small hg.cost hM hj,?_⟩
  have ht' : s ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    exact ⟨by linarith only [hf.start,ht.1,h.time.short],ht.2.trans_lt hf.stop⟩
  rw [ClockVariation.space_event] at hp ⊢
  exact hs.gradients ⟨ε,D,r,R,F,ζ,N,q,p₀,P,C,τ,a,x,T,U,d,ξ,u,w,t,s,_,_,h,g,hg,hq,hE,ht',
    inner_label g.size.1 (abs_le.mp ((hf.labels hz).trans hw)),hp.smooth,hp.gap,hflat⟩ rfl

end MHDFourCusp.Terminal.EntranceCell
end

import MHDFourCusp.LowerMatrixTrace

/-!
# Transporting the entrance estimates to a matching chart

Matching is only required as a germ at the initial face. There
is no hypothesis identifying minimizers at positive times.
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
open MHD.PressureWord
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}

variable {E D₁ : ℝ}

open MHD.PressureWord.LowerMatrix
variable {f : PressureRows.Chart} {v : ℝ → ℝ} {D₂ c : ℝ}


theorem NormalCosts.Certified.trace {k : NormalCosts i ρ L κ M Λ}
    (hn : k.Certified v B (chart u w ρ) ε)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hw : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hsmall : Leading.shift i L ρ * ε ≤ i.k/50)
    (hc : Cell q ρ L κ M K B u w) :
    PressureTrace i B (chart u w ρ) ε (stateBound i ρ L κ M + 1) k.D₁ := by
  have h₀ := left_mem_Icc.mpr B.time
  refine ⟨⟨?_,fun z hz j => (hn.normalized _ h₀ z hz).2.2 j⟩,
    label_face h g hg hw hf,?_⟩
  · intro z hz
    have hs := Metric.mem_closedBall.mp (hn.normalized _ h₀ z hz).2.1.1
    rw [dist_zero_right] at hs
    exact hs.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨z,hz⟩ := (hc.strip.minimum h₀).1
  refine ⟨z,z.property,hz.le.trans ?_⟩
  have hb := (abs_le.mp hc.clock.entrance).2
  linarith only [hb,mul_le_mul_of_nonneg_right hsmall (pow_pos h.time.pos 51).le]

namespace PrefixCosts
variable (k : PrefixCosts i κ R D D₂ A Λ)

def Continuations (ε : ℝ) (ψ : ℝ → ℝ) (B : Box) (f : PressureRows.Chart) :=
  ∀ (b : Box) (g : PressureRows.Chart) (v : ℝ → ℝ), g.e = branch i ε →
    MatchesFace B f b g → Tube b g v rest κ R D (fraction i * ε) →
    b.stop-b.start < (51/49)*ε^50 ∧ (Second b g D₂ → k.Ready ψ b g ε (fraction i))

theorem continuation (hr : LowRadius i κ H) (hD : 0 < D₂) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ψ, LowerMatrix.Profile ψ (k.Δ*ε^2) ∧
      ∀ (B : Box) (f : PressureRows.Chart), PressureTrace i B f ε R A →
        k.Continuations ε ψ B f := by
  filter_upwards [self_mem_nhdsWithin,k.regular hr hD (fraction i)] with ε he h
  obtain ⟨ψ,hψ,hp⟩ := h
  refine ⟨ψ,hψ,fun B f h b g v hg hm ht => ?_⟩
  have hj := h.transfer hm
  have hu := hj.duration ht he
  have hl : b.stop-b.start ≤ 2*ε^50 :=
    hu.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (le_of_lt he) _))
  exact ⟨hu,fun hd => hp b g v hg ht hd hl hj.toNormalFace hj.floor⟩

end PrefixCosts
end MHDFourCusp.Terminal.EntranceCell
end

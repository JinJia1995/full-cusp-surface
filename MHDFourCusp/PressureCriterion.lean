import MHDFourCusp.PressureScale
import MHDFourCusp.LowerMatrixFloor

/-!
# A pressure strip criterion in terms of entrance and collar derivatives

The multiplier is constructed after the trial bounds are fixed. The
two numerical tests at the entrance refer to ordinary derivatives and
constants. No inequality for a differentiated source, energy or time
derivative on the interval is required.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Closing
open Cusp Set
open PressureRows (Chart Eigen)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (sliceSup energy damping augmented vol EndSigns bigBound CollarData)
open LowerMatrix (Prepared)
open scoped ContDiff

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {V S δ₁ B C j J₀ T A I E Z O : ℝ}


open LowerMatrix (Plan Profile Exterior)
variable {η κ ε ν₀ Δ X Y W F : ℝ}


namespace Constants
variable (k : Constants q.e u r R D c₀ K δ₁ M H V L S j N)

def Design (κ ν₀ Δ : ℝ) := Plan k.G k.L₁ H κ k.level ν₀ Δ

theorem design (g : Recovery.Bounds q.e u r R δ₁ B M H C K) (hκ : 0 < κ) :
    ∃ ν₀ Δ, k.Design κ ν₀ Δ :=
  LowerMatrix.plan k.G k.level k.first.large g.test.metric hκ

def baseLoad (b : Box) (c η ν₀ A E : ℝ) :=
  Sobolev.load b E (k.coefficient c η ν₀) (k.edgeCost b A)

/-- η is measured in units of ε⁴. A geometric criterion for the
exterior hypothesis is given by `LowerMatrix.exterior`. -/
theorem criterion (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
    (h : Tube b q cut u r R D c₀) (a : Bounds b q cut ν δ c L)
    (hs : Recovery.Small b q δ₁) (e : EndSigns b q V)
    (p : k.Design κ ν₀ Δ) (hc : κ*ε ≤ c) (hu : ε ≤ 1)
    (hη : 0 < η) (hj : Exterior b q (Δ*ε^2) (η*ε^4))
    (emb : Sobolev.Embeds b O) (hO : 0 ≤ O)
    (hw : Collar b q N j A) (hi : Hierarchy.sliceBound b q N I b.start) (hE : 0 ≤ E)
    (hS : Sobolev.constant b O A (Hierarchy.constant M H * E) Z ≤ S)
    (scale : ShortStrip.Scale (μ b q) b.start c₀ W F ε)
    (hx : k.baseLoad b c η ν₀ A E ≤ X)
    (hy : Sobolev.factor b O A (Hierarchy.constant M H * E) ≤ Y)
    (he : Hierarchy.constant M H * Hierarchy.input b N I b.start +
      ShortStrip.high W F X ε < E)
    (hl : I + ShortStrip.low W F Y ε ≤ Z) :
    ∃ ψ, Profile ψ (Δ*ε^2) ∧
      ∀ t ∈ Icc b.start b.stop,
        Sobolev.Improved b q ψ (ν₀/ε) N S E Z (ShortStrip.high W F X ε)
          (ShortStrip.low W F Y ε) t ∧
        Hierarchy.direct b q N t ≤ Hierarchy.constant M H * E := by
  have hp := scale.pos
  have hν := p.strength
  have h₀ := (mul_pos p.compression hp).trans_le hc
  obtain ⟨ψ,hψ,h₁,h₂,h₃⟩ := p.prepare h a k.first.large g.test.metric hp hu hc hη hj
  have h₄ := Hierarchy.on_range h₁ g
  have h₅ := Hierarchy.entrance_energy h₁ h₂ g.test h₄ k.exponent hi
  have h₆ : Sobolev.Low b q I b.start := by
    intro β hβ hβ' z hz
    exact (hi β ((Hierarchy.mem_positive (by have := k.order; omega : 0 < N)).mpr
      ⟨hβ,by have := k.order; omega⟩) z hz).1
  have h₇ := k.load_scaled g hp hu hη hν.le h₀ hE b A
  have h₈ : 0 ≤ X := (Sobolev.load_nonneg b hE
    (k.coefficient_nonneg g h₀ hη hν.le) (k.edgeCost_nonneg b A)).trans hx
  have hh := k.scaled g h₁ h₂ hs e h₀ (mul_pos hη (pow_pos hp 4))
    (div_pos hν hp).le h₃ hw emb hO h₆ hE hS scale h₈
    (h₇.trans (div_le_div_of_nonneg_right hx (pow_nonneg hp.le _))) hy
    (lt_of_le_of_lt (add_le_add h₅ le_rfl) he) hl
  refine ⟨ψ,hψ,fun t ht => ⟨hh t ht,?_⟩⟩
  exact (Hierarchy.compare h₁ h₂ g.test h₄ N ht).reverse.trans
    (mul_le_mul_of_nonneg_left (hh t ht).below.le
      (zero_le_one.trans (Hierarchy.constant_one g.test)))

end Constants
end MHDFourCusp.MHD.PressureWord.Closing
end

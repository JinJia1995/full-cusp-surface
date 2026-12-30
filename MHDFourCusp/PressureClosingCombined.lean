import MHDFourCusp.PressureAccumulation
import MHDFourCusp.PressureVolumeSeparateClock
import MHDFourCusp.PrefixLowerAmplitude
import MHDFourCusp.PressureAccumulationCombined

/-!
# The three costs on the physical pressure prefix

The residual `unpaid` is not just a collar: its lower regular part
contains the lower matrix volume term. Split it before integrating.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Closing
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open Top (Tube μ)
open Hierarchy (energy augmented damping)

theorem split_differential_after_lower {q : Chart} {b : Box} {cut : ℝ → ℝ}
    {u : State} {r R D c₀ ν δ c L t G₉ G₄ G₁ Λ low₉ low₁ : ℝ} {N : ℕ}
    (h : Tube b q cut u r R D c₀) (a : Bounds b q cut ν δ c L)
    (ht : t ∈ Ico b.start b.stop)
    (assembly : ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤
        G₉ * μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t +
        G₁ * μ b q t ^ (-(1:ℝ)/2) * augmented b q cut ν N t +
        G₄ * μ b q t ^ (-(4:ℝ)/5) * augmented b q cut ν N t +
        Hierarchy.unpaid b q cut ν N t)
    (lower :
      LowerTest.volume b q cut ν N t ≤
        1/2 * Hierarchy.weighted b q (Hierarchy.lower N) (Hierarchy.waveDamping b q cut ν c) t +
        low₉ * μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t +
        low₁ * μ b q t ^ (-(1:ℝ)/2) * augmented b q cut ν N t)
    (edge : Hierarchy.collars b q cut ν N t ≤ Λ) :
    ∃ d, HasDerivWithinAt (augmented b q cut ν N) d (Ici t) t ∧
      d + 1/2 * damping b q cut ν c c₀ N t ≤
        combinedRate (G₉ + low₉) G₄ (G₁ + low₁) (μ b q t) *
          augmented b q cut ν N t + Λ := by
  obtain ⟨d, hd, hD⟩ := assembly
  refine ⟨d, ?_, ?_⟩
  · have hv : ∀ s, Hierarchy.vol b s = Hierarchy.vol b b.start := fun _ => rfl
    simpa only [Hierarchy.augmented,hv,zero_add] using
      ((hasDerivAt_const t (Hierarchy.vol b b.start)).hasDerivWithinAt.add hd)
  · have htop := h.damping_nonneg N (Ico_subset_Icc_self ht)
    rw [LowerTest.split b q cut ν N t] at hD
    unfold Hierarchy.damping at hD ⊢
    unfold combinedRate
    unfold augmented at hD lower ⊢
    linarith only [hD, lower, edge, htop]

/-- Integrate on the same tube and with the same multiplier throughout.
The priced top, lower and collar bounds are still explicit inputs. -/
theorem integrate_separated_on_prefix {q : Chart} {b : Box} {cut : ℝ → ℝ}
    {u : State} {r R D c₀ ν δ c L t G₉ G₄ G₁ Λ low₉ low₁ : ℝ} {N : ℕ}
    (h : Tube b q cut u r R D c₀) (a : Bounds b q cut ν δ c L)
    (h₉ : 0 ≤ G₉ + low₉) (h₄ : 0 ≤ G₄) (h₁ : 0 ≤ G₁ + low₁) (hΛ : 0 ≤ Λ)
    (hupper : ∀ s ∈ Ico b.start b.stop,
      ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici s) s ∧
        d + damping b q cut ν c c₀ N s ≤
          G₉ * μ b q s ^ (-(9:ℝ)/10) * augmented b q cut ν N s +
          G₁ * μ b q s ^ (-(1:ℝ)/2) * augmented b q cut ν N s +
          G₄ * μ b q s ^ (-(4:ℝ)/5) * augmented b q cut ν N s +
          Hierarchy.unpaid b q cut ν N s)
    (hlower : ∀ s ∈ Ico b.start b.stop,
      LowerTest.volume b q cut ν N s ≤
        1/2 * Hierarchy.weighted b q (Hierarchy.lower N) (Hierarchy.waveDamping b q cut ν c) s +
        low₉ * μ b q s ^ (-(9:ℝ)/10) * augmented b q cut ν N s +
        low₁ * μ b q s ^ (-(1:ℝ)/2) * augmented b q cut ν N s)
    (hedge : ∀ s ∈ Ico b.start b.stop, Hierarchy.collars b q cut ν N s ≤ Λ)
    (ht : t ∈ Icc b.start b.stop) :
    augmented b q cut ν N t + (∫ s in b.start..t, 1/2 * damping b q cut ν c c₀ N s) ≤
      Real.exp (combinedPotential (G₉+low₉) G₄ (G₁+low₁) c₀ (μ b q b.start)) *
        (augmented b q cut ν N b.start + Λ*(t-b.start)) := by
  have cu : ContinuousOn (augmented b q cut ν N) (Icc b.start b.stop) :=
    (continuousOn_const (c := Hierarchy.vol b b.start)).add (Hierarchy.energy_cont h ν N)
  refine accumulate_combined h.clock h₉ h₄ h₁ hΛ cu
    (continuousOn_const.mul (Hierarchy.damping_cont h ν c N)) ?_ ?_ ht
  · intro s hs
    obtain ⟨he,hd⟩ := Hierarchy.nonneg h a N hs
    exact ⟨add_nonneg (Hierarchy.vol_pos b hs) he, mul_nonneg (by norm_num) hd⟩
  · intro s hs
    exact split_differential_after_lower h a hs (hupper s hs) (hlower s hs) (hedge s hs)

end MHDFourCusp.MHD.PressureWord.Closing
end

#print axioms MHDFourCusp.MHD.PressureWord.Closing.integrate_separated_on_prefix

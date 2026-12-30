import MHDFourCusp.SmallMassRaw
import MHDFourCusp.SmallDensity

/-!
# Comparison of the integrated pressure energies

The pointwise change of units precedes integration and the sum over
positive words. The comparison constant is that of the unscaled
normal inverse and metric on the compact set of normalized states.
No bound on the inverse spacing enters this constant.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallDensity
open Cusp Set
open PressureRows (Chart Eigen)
open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open LowerMatrix (normalized)
open Hierarchy (weighted positive energy constant)
open Cusp.Equivalence (Compare)
open Top (Tube)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L ε : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

variable {e : Eigen}

theorem constant_one (g : StripNorm.UniformTest (symbols e) Top.form K M H) :
    1 ≤ constant M H :=
  one_le_mul_of_one_le_of_one_le (by norm_num)
    (StripNorm.testedCost_one g.major g.metric)

variable (h : Tube b q cut u r R D c₀)
include h

theorem compare (a : Bounds b q cut ν δ c L) (he : 0 < ε)
    (heq : q.e = e.scaled ε) (g : StripNorm.UniformTest (symbols e) Top.form K M H)
    (hk : b.On (fun x => normalized ε (state q x) ∈ K))
    (N : ℕ) (ht : t ∈ Icc b.start b.stop) :
    Compare (constant M H) (energy b q cut ν N t) (direct ε b q N t) := by
  rw [Hierarchy.energy_identity h ν N ht]
  refine Compare.finset_sum (constant_one g) ?_
  intro α _
  refine Compare.scale (Hierarchy.mass_compare (Hierarchy.measured_joint h ν N α)
    (raw_joint h ε N α) (constant_one g) ?_ ht)
    (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le
  exact fun s hs z hz => at_point (h.smooth s hs z hz) (h.upper s hs z hz) he heq g
    (hk s hs z hz) N α ((h.column α).comparison a s hs z hz)

theorem slice_energy {C A : ℝ} (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (hb : Hierarchy.sliceBound b q N A t)
    (hc : Compare C (energy b q cut ν N t) (direct ε b q N t))
    (hu : direct ε b q N t ≤ Hierarchy.direct b q N t) :
    energy b q cut ν N t ≤ C * Hierarchy.input b N A t :=
  hc.forward.trans (mul_le_mul_of_nonneg_left (hu.trans (Hierarchy.slice_input h ht hN hb))
    (zero_le_one.trans hc.one))

/-- Changing the multiplier at a fixed slice costs two comparisons.
There is no intervening conversion back to the original norm. -/
theorem exchange {cut' : ℝ → ℝ} {ν' δ' c' L' D' c₁ r' R' : ℝ}
    (a : Bounds b q cut ν δ c L) (h' : Tube b q cut' u r' R' D' c₁)
    (a' : Bounds b q cut' ν' δ' c' L') (he : 0 < ε)
    (heq : q.e = e.scaled ε) (g : StripNorm.UniformTest (symbols e) Top.form K M H)
    (hk : b.On (fun x => normalized ε (state q x) ∈ K))
    (N : ℕ) (ht : t ∈ Icc b.start b.stop) :
    Compare ((constant M H)^2) (energy b q cut ν N t) (energy b q cut' ν' N t) := by
  have p := compare h a he heq g hk N ht
  have p' := compare h' a' he heq g hk N ht
  rw [sq]
  exact p.trans ⟨p'.one,p'.reverse,p'.forward⟩

end MHDFourCusp.MHD.PressureWord.SmallDensity
end

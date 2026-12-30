import MHDFourCusp.PressureConstants

/-!
# The closed differential inequality for a regular pressure tube

The only contribution from outside the energy is the cutoff flux
estimated on the regular collar. No error integral, top derivative,
normal inversion or inequality for the time derivative of the
energy is supplied as a hypothesis.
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


namespace Constants
variable (k : Constants q.e u r R D c₀ K δ₁ M H V L S j N)

def level := LowerTest.level N (bigBound S R V L) k.A k.L₂ M H

def coefficient (c J₀ T : ℝ) := k.high +
  LowerTest.fee N M k.L₁ k.L₂ (bigBound S R V L) k.P c J₀ T * Hierarchy.constant M H

def edgeCost (b : Box) (A : ℝ) := Hierarchy.collarPrice b N k.collar A

def Ready (b : Box) (cut : ℝ → ℝ) (ν c J₀ T : ℝ) :=
  Prepared b q cut ν k.G k.L₁ H c k.level J₀ T


theorem edgeCost_nonneg (b : Box) (A : ℝ) : 0 ≤ k.edgeCost b A :=
  Hierarchy.collarPrice_nonneg k.collar_pos b N A

theorem fee_nonneg (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
    (hc : 0 < c) (hj : 0 < J₀) (ht : 0 ≤ T) :
    0 ≤ LowerTest.fee N M k.L₁ k.L₂ (bigBound S R V L) k.P c J₀ T :=
  LowerTest.fee_nonneg N g.test.major k.first.large k.large
    ((zero_le_one.trans k.products).trans (le_max_left _ _)) k.price_pos hc hj ht

theorem coefficient_nonneg (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
    (hc : 0 < c) (hj : 0 < J₀) (ht : 0 ≤ T) : 0 ≤ k.coefficient c J₀ T :=
  add_nonneg k.high_pos (mul_nonneg (k.fee_nonneg g hc hj ht)
    (zero_le_one.trans (Hierarchy.constant_one g.test)))

variable (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
  (h : Tube b q cut u r R D c₀) (a : Bounds b q cut ν δ c L)
  (hs : Recovery.Small b q δ₁) (e : EndSigns b q V) (hc : 0 < c)
  (hj : 0 < J₀) (ht' : 0 ≤ T)
  (p : k.Ready b cut ν c J₀ T)
include g h a hs e hc hj ht' p


theorem differential (ht : t ∈ Ico b.start b.stop) (ha : sliceSup b q N S t)
    (hv : CollarData b q cut ν N j A t) :
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + 1/2 * damping b q cut ν c c₀ N t ≤
      k.coefficient c J₀ T * μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t +
        k.edgeCost b A := by
  obtain ⟨d,hd,he⟩ := k.high_bound q b cut rfl h hs e ν δ c a t ht ha
  have hi := Ico_subset_Icc_self ht
  have hk := Hierarchy.on_range h g
  have htst : b.On (LowerTest.Test q cut ν N k.G k.L₁ k.L₂ M H
      (bigBound S R V L) k.A c J₀ T) := fun s hs z hz =>
    ⟨p.threshold s hs z hz,p.extra s hs z hz⟩
  have hl := LowerTest.mass h g a hc e k.low k.full k.separation k.first k.rows htst hi ha
  have hb := Hierarchy.collar_uniform_bound h hi k.exponent k.collar_pos k.edge hk hv
  have hB := (Hierarchy.compare h a g.test hk N hi).reverse
  have hU := hB.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Hierarchy.vol_pos b hi)) (zero_le_one.trans (Hierarchy.constant_one g.test)))
  have h₁ := mul_le_mul_of_nonneg_left hU (mul_nonneg (k.fee_nonneg g hc hj ht')
    (Real.rpow_pos_of_pos (h.clock.pos t hi) (-(9:ℝ)/10)).le)
  refine ⟨d,hd,?_⟩
  rw [LowerTest.split] at he
  unfold LowerTest.ρ at hl
  unfold coefficient edgeCost
  unfold Hierarchy.damping at he ⊢
  unfold augmented at he ⊢
  linarith only [he,hl,hb,h₁,h.damping_nonneg N hi]

end Constants
end MHDFourCusp.MHD.PressureWord.Closing
end

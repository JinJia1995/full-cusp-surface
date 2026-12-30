import MHDFourCusp.RecoveryWeight
import MHDFourCusp.PressureNext

/-!
# The pressure estimate after recovery of the label terms

The fine source square has the prefactor μ^(3/5). Use this power for
the time shift in each recovered derivative. The resulting cost for
order N derivatives multiplies the existing energy with an integrable
coefficient. The residual source contains only the other tests and
the lower-order sources from the normal equation.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box)
open Top (Tube μ)
open Hierarchy (energy weighted)
open StripNorm (topWords mem_topWords)

def hitFactor (N : ℕ) (B C D : ℝ) := (N:ℝ) * (C * D)^2 * B^2

def coefficient (N : ℕ) (B M L C D : ℝ) :=
  fineFactor M L * (hitFactor N B C D * ((N:ℝ) * cost M L))

def surcharge (N : ℕ) (B M L C D : ℝ) :=
  ((topWords Index N).card : ℝ) * coefficient N B M L C D

/-- The singleton inputs to the first square have zero state in the
label slot. Every source in the second term has order N − 1. -/
def fineRest (b : Box) (q : Chart) (N : ℕ) (B M L C D : ℝ) (α : Word) (t : ℝ) :=
  fineFactor M L * (adjusted b q N α t * b.mass (reducedSq q α) t +
    hitFactor N B C D * (adjusted b q N α t * shorter b q α t))

def dataRest (b : Box) (q : Chart) (N : ℕ) (B M L C D c₀ H₀ R : ℝ) (α : Word) (t : ℝ) :=
  fineRest b q N B M L C D α t +
    Top.weight b q N α t * (μ b q t ^ ((8:ℝ)/5) * b.mass (Top.roughSq q α) t +
      |b.collar (Top.current q α) t|) +
    Top.multiplier N c₀ * Top.gainCost H₀ R * b.mass (Top.shiftedSq b q N α t) t

def residualCost (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν B M L C D c₀ H₀ R : ℝ)
    (N : ℕ) (t : ℝ) :=
  weighted b q (Hierarchy.positive N) (Hierarchy.valueLeft b q) t +
    weighted b q (Hierarchy.lower N) (Hierarchy.remaining b q cut ν) t +
    μ b q t ^ (-(4:ℝ)/5) * ∑ α ∈ topWords Index N, dataRest b q N B M L C D c₀ H₀ R α t

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R δ B M L C D c₀ t : ℝ}
  {K : Set Q} {α : Word} {N : ℕ} {ν a c P : ℝ}

theorem control_le (h : Tube b q cut u r R D c₀)
    (ha : PressureEnergy.Solution.Bounds b q cut ν a c P)
    (ht : t ∈ Icc b.start b.stop) (N : ℕ) :
    control b q N t ≤ energy b q cut ν N t :=
  add_le_add (le_add_of_nonneg_right
    (Hierarchy.positive_sum h ht (fun β => ((h.column β).nonneg ha ht).1))) le_rfl

namespace Bounds
variable (g : Bounds q.e u r R δ B M L C K) (h : Tube b q cut u r R D c₀)
include g

theorem coefficient_nonneg (N : ℕ) (D : ℝ) : 0 ≤ coefficient N B M L C D := by
  have hs := g.stateCost_pos
  have hg := g.geoCost_pos
  exact mul_nonneg (fineFactor_nonneg _ _) (by unfold hitFactor cost; positivity)

theorem surcharge_nonneg (N : ℕ) (D : ℝ) : 0 ≤ surcharge N B M L C D :=
  mul_nonneg (Nat.cast_nonneg _) (g.coefficient_nonneg N D)

include h

theorem fine_weighted (hs : Small b q δ) (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ N) (hα : α.length = N) :
    adjusted b q N α t * b.mass (Top.fineSq q α) t ≤
      coefficient N B M L C D * control b q N t + fineRest b q N B M L C D α t := by
  refine (mul_le_mul_of_nonneg_left (g.fine_mass h ht (hN.trans_eq hα.symm))
    (adjusted_nonneg h ht N α)).trans ?_
  rw [mul_left_comm _ (fineFactor M L), mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (g.hit_weighted h hs ht hα))
    (fineFactor_nonneg _ _)).trans_eq ?_
  unfold coefficient fineRest hitFactor
  ring

theorem data_bound (hs : Small b q δ) (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ N) (hα : α.length = N) (H₀ : ℝ) :
    Top.dataCost b q N c₀ H₀ R α t ≤
      coefficient N B M L C D * control b q N t + dataRest b q N B M L C D c₀ H₀ R α t := by
  have hh := g.fine_weighted h hs ht hN hα
  unfold adjusted at hh
  unfold Top.dataCost Top.amount dataRest
  linarith only [hh]

/-- Pay for the recovered label terms out of the energy. This uses only
the same minimum-spacing exponent as the lower-order tests. -/
theorem remainder_le (ha : PressureEnergy.Solution.Bounds b q cut ν a c P)
    (hs : Small b q δ) (ht : t ∈ Icc b.start b.stop) (hN : 2 ≤ N) (H₀ : ℝ) :
    Hierarchy.remainder b q cut ν c₀ H₀ R N t ≤
      surcharge N B M L C D * μ b q t ^ (-(9:ℝ)/10) * energy b q cut ν N t +
        residualCost b q cut ν B M L C D c₀ H₀ R N t := by
  have hc := control_le h ha ht N
  have hw := Real.rpow_le_rpow_of_exponent_ge (h.clock.pos t ht) (h.mu_le_one ht)
    (show -(9:ℝ)/10 ≤ -(4:ℝ)/5 by norm_num)
  have he : 0 ≤ control b q N t := add_nonneg
    (Hierarchy.positive_sum h ht (Hierarchy.first_nonneg h ht)) (h.total_nonneg ht N)
  have hp := mul_le_mul_of_nonneg_left
    (mul_le_mul hw hc he (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le)
    (g.surcharge_nonneg N D)
  have hb := Finset.sum_le_sum (s := topWords Index N)
    fun α hα => g.data_bound h hs ht hN (mem_topWords.mp hα) H₀
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hb
  have hf := mul_le_mul_of_nonneg_left hb
    (Real.rpow_pos_of_pos (h.clock.pos t ht) (-(4:ℝ)/5)).le
  unfold Hierarchy.remainder Top.forcingCost Top.squareCost residualCost
  unfold surcharge at hp ⊢
  linarith only [hp,hf]

end Bounds

export Bounds (remainder_le)

/-- Four-family pressure estimate with the normal singleton terms removed
from the required residual bound. The threshold and the coefficient
constants are independent of the minimum spacing on the strip. -/
theorem pressure_estimate (i : Family) (hu : u ∈ oblique) {d : ℝ} (hd : d ≠ 0) :
    ∃ e : PressureRows.Eigen, e.Magnetosonic i u d ∧ ∃ r > (0:ℝ), ∃ H₀ > (0:ℝ),
      ∀ R D c₀ : ℝ, 0 ≤ D → ∃ δ > (0:ℝ), ∃ B M L C : ℝ, ∃ n : ℕ, ∀ N ≥ n,
      ∀ (q : Chart) (b : Box) (cut : ℝ → ℝ), q.e = e → Tube b q cut u r R D c₀ →
      Small b q δ → ∀ ν a c P, PressureEnergy.Solution.Bounds b q cut ν a c P →
      ∀ F A ε : ℝ, 0 ≤ F → energy b q cut ν N b.start ≤ A * ε^2 →
        (∀ t ∈ Ico b.start b.stop, residualCost b q cut ν B M L C D c₀ H₀ R N t ≤
          F * μ b q t ^ (-(9:ℝ)/10) * (energy b q cut ν N t + ε^2)) →
        Hierarchy.budget b q cut ν c c₀ N + ε^2 ≤
          Real.exp (10 * (Hierarchy.rate N c₀ P + (surcharge N B M L C D + F))/c₀) *
            (A+1) * ε^2 := by
  obtain ⟨e,he,r₁,h₁,H₀,hH,hp⟩ := Hierarchy.pressure_estimate i hu hd
  obtain ⟨r₂,h₂,hr⟩ := uniform he hu
  refine ⟨e,he,min r₁ r₂,lt_min h₁ h₂,H₀,hH,?_⟩
  intro R D c₀ hD
  obtain ⟨δ,B,M,L,C,K,g⟩ := hr R
  obtain ⟨n,hn⟩ := hp R D c₀ hD
  refine ⟨δ,g.positive,B,M,L,C,max 2 n,?_⟩
  intro N hN q b cut hq h hs ν a c P ha F A ε hF hA hf
  subst e
  have ht₁ : Tube b q cut u r₁ R D c₀ :=
    {h with close := fun t ht z hz => (h.close t ht z hz).trans (min_le_left _ _)}
  have ht₂ : Tube b q cut u r₂ R D c₀ :=
    {h with close := fun t ht z hz => (h.close t ht z hz).trans (min_le_right _ _)}
  have hh := hn N ((le_max_right _ _).trans hN) q b cut rfl ht₁ ν a c P ha
  refine hh.2 _ A ε (add_nonneg (g.surcharge_nonneg N D) hF) hA ?_
  intro t ht
  have hi := Ico_subset_Icc_self ht
  have hb := g.remainder_le ht₂ ha hs hi ((le_max_left _ _).trans hN) H₀
  have hx := mul_nonneg (mul_nonneg (g.surcharge_nonneg N D)
    (Real.rpow_pos_of_pos (h.clock.pos t hi) (-(9:ℝ)/10)).le) (sq_nonneg ε)
  linarith only [hb,hf t ht,hx]

end MHDFourCusp.MHD.PressureWord.Recovery
end

import MHDFourCusp.PressureBasePaid
import MHDFourCusp.RecoveryEstimate

/-!
# The remaining volume terms of the pressure estimate

We sum the exchanged derivatives with their own weights. We retain
the six types of terms that still require an estimate, distinguishing
the three collar fluxes from the three volume tests.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (UniformTest testedCost topWords lowPower)
open scoped ContDiff
open Cusp.Equivalence (Compare)
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

variable {P F G A S P₁ C₁ B C H₀ δ₁ : ℝ}

def topTerm (b : Box) (q : Chart) (N : ℕ) (B M H C D : ℝ) (α : Word) (t : ℝ) :=
  Recovery.fineRest b q N B M H C D α t +
    Top.weight b q N α t * (μ b q t ^ ((8:ℝ)/5) * b.mass (Top.roughSq q α) t)

def topCollar (b : Box) (q : Chart) (N : ℕ) (t : ℝ) :=
  ∑ α ∈ topWords Index N, Top.weight b q N α t * |b.collar (Top.current q α) t|

def rest (b : Box) (q : Chart) (cut : ℝ → ℝ) (N : ℕ) (ν B M H C D t : ℝ) :=
  baseRest b q cut ν M H N t +
    μ b q t ^ (-(4:ℝ)/5) * ((∑ α ∈ topWords Index N, topTerm b q N B M H C D α t) +
                            topCollar b q N t)

def exchangePrice (N : ℕ) (c₀ H₀ R A S M H : ℝ) :=
  (topWords Index N).card * (Top.multiplier N c₀ * Top.gainCost H₀ R) *
    (2 * (Products.cost N A S)^2 * constant M H)

def priceSum (N : ℕ) (c₀ L H₀ R A S M H P F G P₁ B C D : ℝ) :=
  rate N c₀ L + Recovery.surcharge N B M H C D +
    basePrice N A S M H P F G P₁ + exchangePrice N c₀ H₀ R A S M H

variable (h : Tube b q cut u r R D c₀) (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
include h g

theorem on_range : b.On (fun x => state q x ∈ K) :=
  fun _ hs _ hz => g.in_domain (h.close _ hs _ hz) (h.bounded _ hs _ hz)

theorem exchange_paid (a : Bounds b q cut ν δ c L) (hH : 0 < H₀)
    (ht : t ∈ Icc b.start b.stop) (hn : 0 < N)
    (ha : sliceSup b q N S t) (hv : valueCost q K N A) :
    μ b q t ^ (-(4:ℝ)/5) * (∑ α ∈ topWords Index N,
      Recovery.dataRest b q N B M H C D c₀ H₀ R α t) ≤
    exchangePrice N c₀ H₀ R A S M H * μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t +
    μ b q t ^ (-(4:ℝ)/5) * ((∑ α ∈ topWords Index N, topTerm b q N B M H C D α t) +
      topCollar b q N t) := by
  let Λ := Top.multiplier N c₀ * Top.gainCost H₀ R
  have hG : 0 ≤ Λ := mul_nonneg (h.multiplier_nonneg N) (Top.gainCost_nonneg hH.le _)
  have hk := on_range h g
  have h₁ : (∑ α ∈ topWords Index N, Recovery.dataRest b q N B M H C D c₀ H₀ R α t) ≤
      ((topWords Index N).card : ℝ) * (Λ * (2 * valueBudget b q N A S t)) +
        ((∑ α ∈ topWords Index N, topTerm b q N B M H C D α t) + topCollar b q N t) := by
    unfold topCollar
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α hα => ?_
    have hu := mul_le_mul_of_nonneg_left (shifted_mass h ht hn ha hv hk hα) hG
    unfold Recovery.dataRest topTerm
    dsimp only [Λ] at hu ⊢
    linarith only [hu]
  have h₂ := mul_le_mul_of_nonneg_left (budget_bound h g.test hk a ht N A S
    (show -(9:ℝ)/10 ≤ -4/5 by norm_num))
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (topWords Index N).card) (mul_nonneg hG zero_le_two))
  refine (mul_le_mul_of_nonneg_left h₁ (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  unfold exchangePrice
  dsimp only [Λ] at h₂ ⊢
  linarith only [h₂]

theorem accounted {C₀ : ℝ}
    (a : Bounds b q cut ν δ c L) (hs : Recovery.Small b q δ₁)
    (w₀ : Top.Controlled q.e u r R D C₀) (hc : 0 ≤ C₀)
    (ge : Top.Envelope q.e u r H₀) (hH : 0 < H₀) (hN : Top.Large N C₀ c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hn : 2 ≤ N)
    (v : StripNorm.GeoRange (symbols q.e) K D P)
    (s : StripNorm.GeoFormCost (symbols q.e) Top.form K D P F)
    (hF : 0 ≤ F) (z : Top.Range q.e K D P₁ C₁) (e : EndSigns b q G)
    (hv : valueCost q K N A)
    (ht : t ∈ Ico b.start b.stop) (ha : sliceSup b q N S t) :
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤ priceSum N c₀ L H₀ R A S M H P F G P₁ B C D *
        μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t + rest b q cut N ν B M H C D t := by
  obtain ⟨d,hd,he⟩ := reduced h a w₀ hc ge hH hN hA ht
  have hi := Ico_subset_Icc_self ht
  have hm := h.clock.pos t hi
  have h₁ := g.remainder_le h a hs hi hn H₀
  have h₂ := base_paid h g.test v s hF z (on_range h g) e a hi (by omega) ha hv
  have h₃ := exchange_paid h g a hH hi (by omega) ha hv
  have h₄ := mul_le_mul_of_nonneg_left (vol_pos b hi)
    (mul_nonneg (add_nonneg (rate_pos h a N) (g.surcharge_nonneg N D))
      (Real.rpow_pos_of_pos hm (-(9:ℝ)/10)).le)
  refine ⟨d,hd,?_⟩
  unfold Recovery.residualCost at h₁
  unfold priceSum rest
  unfold augmented at h₂ h₃ ⊢
  linarith only [he,h₁,h₂,h₃,h₄]

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

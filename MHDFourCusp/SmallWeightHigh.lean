import MHDFourCusp.SmallWeight
import MHDFourCusp.PressureHigh

/-!
# The positive-order hierarchy with local coefficient control

The low-order estimates are unchanged. In the top equation we apply
the absorption estimate on the given chart. All other constants are
still chosen uniformly on the compact range.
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
open Top (Tube μ Envelope Large)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

variable {P F G A S P₁ C₁ B C H₀ δ₁ : ℝ}

open PressureRows (Eigen)

section
variable (h : Tube b q cut u r R D c₀)
include h

theorem differential_on (a : Bounds b q cut ν δ c L)
    (g : Top.ControlledOn b q C) (hc : 0 ≤ C)
    (ge : Envelope q.e u r H) (hH : 0 < H) (hN : Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Ico b.start b.stop) :
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤
        (2 + Top.multiplier N c₀) * μ b q t ^ (-(4:ℝ)/5) * Top.total b q N t +
          loads b q cut ν L c₀ H R N t := by
  obtain ⟨d₁,h₁,he⟩ := first_rate h ht (positive N)
  obtain ⟨d₂,h₂,hf⟩ := wave_rate h a ht (lower N)
  obtain ⟨d₃,h₃,hg⟩ := h.differential_on g hc ge hH hN hA ht
  refine ⟨_,(h₁.add h₂).add h₃,?_⟩
  unfold damping loads
  linarith only [he,hf,hg]

theorem reduced_on (a : Bounds b q cut ν δ c L)
    (g : Top.ControlledOn b q C) (hc : 0 ≤ C)
    (ge : Top.Envelope q.e u r H) (hH : 0 < H) (hN : Top.Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Ico b.start b.stop) :
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤
        rate N c₀ L * μ b q t ^ (-(9:ℝ)/10) * energy b q cut ν N t +
          remainder b q cut ν c₀ H R N t := by
  obtain ⟨d,hd,he⟩ := differential_on h a g hc ge hH hN hA ht
  have ht' := Ico_subset_Icc_self ht
  have hp : 0 ≤ 2+Top.multiplier N c₀ := add_nonneg (by norm_num) (h.multiplier_nonneg N)
  have hw := Real.rpow_le_rpow_of_exponent_ge (h.clock.pos t ht') (h.mu_le_one ht')
    (show -(9:ℝ)/10 ≤ -(4:ℝ)/5 by norm_num)
  have hf : 0 ≤ weighted b q (positive N) (first b q) t := positive_sum h ht' (first_nonneg h ht')
  have hu : 0 ≤ weighted b q (lower N) (wave b q cut ν) t := positive_sum h ht'
    (fun α => ((h.column α).nonneg a ht').1)
  have hb : Top.total b q N t ≤ energy b q cut ν N t := le_add_of_nonneg_left (add_nonneg hf hu)
  have hz := mul_le_mul (mul_le_mul_of_nonneg_left hw hp) hb (h.total_nonneg ht' N)
      (mul_nonneg hp (Real.rpow_pos_of_pos (h.clock.pos t ht') _).le)
  exact ⟨d,hd,he.trans ((add_le_add hz (reduction h a ht' N H)).trans_eq (by unfold rate; ring))⟩

variable (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
include g

theorem accounted_on {C₀ : ℝ}
    (a : Bounds b q cut ν δ c L) (hs : Recovery.Small b q δ₁)
    (w₀ : Top.ControlledOn b q C₀) (hc : 0 ≤ C₀)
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
  obtain ⟨d,hd,he⟩ := reduced_on h a w₀ hc ge hH hN hA ht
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

end

/-- This cost is independent of the tube and its minimum spacing.
The local test is applied after the chart and the box have been fixed. -/
def HighWith (e : Eigen) (u : State) (r R D c₀ δ₁ G L S : ℝ) (N : ℕ) (Γ Z : ℝ) :=
  ∀ (q : Chart) (b : Box) (cut : ℝ → ℝ), q.e = e → Tube b q cut u r R D c₀ →
    Top.ControlledOn b q Z →
    Recovery.Small b q δ₁ → EndSigns b q G →
    ∀ ν δ c, Bounds b q cut ν δ c L →
    ∀ t ∈ Ico b.start b.stop, sliceSup b q N S t →
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤
        Γ * μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t + unpaid b q cut ν N t

variable {e : Eigen} {i : Family} {W : Set Q} {C₀ : ℝ}

theorem high_on_tube (g : Recovery.Bounds e u r R δ₁ B M H C K)
    (dom : ∀ z ∈ K, z.1 ∈ Ω)
    (hc : 0 ≤ C₀)
    (ge : Top.Envelope e u r H₀) (hH : 0 < H₀) (hN : Top.Large N C₀ c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hn : 2 ≤ N)
    (hD : 0 ≤ D) (G L : ℝ) (hS : 1 ≤ S) :
    ∃ Γ ≥ (0:ℝ), HighWith e u r R D c₀ δ₁ G L S N Γ C₀ := by
  have hs (z) (hz : z ∈ K) := Top.form_smooth (dom z hz)
  obtain ⟨P₁,C₁,z⟩ := g.test.high_range g.compact hs none normalIndex sideIndex hD
  obtain ⟨P,hP,v⟩ := StripNorm.geoRange_exists g.compact g.test.regular D
  obtain ⟨F,hF,s⟩ := StripNorm.geoFormCost_exists g.compact g.test.regular hs D P hP
  obtain ⟨A,hv⟩ := Products.finite_cost g.compact
    (fun z hz => ValueRate.rhs_smooth (g.test.regular z hz)) N
  have hu : 1 ≤ bigBound S R G L := hS.trans (le_max_left _ _)
  obtain ⟨T,_,p⟩ := Recovery.Product.uniform N g.compact hu g.test.regular
  let Γ := priceSum N c₀ L H₀ R A S M H P F G P₁ B C D +
    volumePrice N (bigBound S R G L) T B M H C D
  refine ⟨max Γ 0,le_max_right _ _,?_⟩
  intro q b cut he h w₀ hsm hen ν δ c a t ht ha
  subst e
  have hi := Ico_subset_Icc_self ht
  obtain ⟨d,hd,hb⟩ := accounted_on h g a hsm w₀ hc ge hH hN hA hn v s hF z hen hv ht ha
  have ho := volume_paid h g a hen p hi hn ha hA
  refine ⟨d,hd,?_⟩
  have hx : 0 ≤ augmented b q cut ν N t := add_nonneg (vol_pos b hi) (nonneg h a N hi).1
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left Γ 0)
      (Real.rpow_pos_of_pos (h.clock.pos t hi) _).le) hx) le_rfl)
  unfold Γ
  linarith only [hb,ho]

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

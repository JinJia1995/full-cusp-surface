import MHDFourCusp.PressureEmbeddingDrift
import MHDFourCusp.PressureResidual

/-!
# Inputs to the coupled pressure estimate

Only the differential bound depends on the choice of branch and
multipliers. It is needed while the energy is below M and while the
supremum bounds used in the products hold. The latter bounds will
follow from the energy on the preceding interval.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open PressureEnergy.Solution (Bounds)
open Top (Tube μ)
open Hierarchy (direct energy sliceSup vol)

def Trial (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (S M Γ Λ : ℝ) :=
  ∀ t ∈ Ico b.start b.stop, energy b q cut ν N t ≤ M → sliceSup b q N S t →
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d ≤ Γ * μ b q t ^ (-(9:ℝ)/10) * (vol b t + energy b q cut ν N t) + Λ

def load (b : Box) (M Γ Λ : ℝ) :=
  Γ * (vol b b.start + M) + Λ

def Increment (b : Box) (q : Chart) (Y t : ℝ) :=
  ∀ β : Word, β.length ≤ 13 → ∀ z ∈ Icc b.lo b.hi,
    ‖path q β z t - path q β z b.start‖ ≤ Y

/-- X and Y are the allowed changes from the entrance. -/
structure Improved (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ)
    (S M L X Y t : ℝ) : Prop where
  below : energy b q cut ν N t < M
  energy_le : energy b q cut ν N t ≤ energy b q cut ν N b.start + X
  change : Increment b q Y t
  low : Low b q L t
  products : sliceSup b q N S t

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State} {r R D c₀ : ℝ}
  {t A M C L S Γ Λ X Y I : ℝ} {N : ℕ} {β : Word} {z : Space}
  {ν δ c F δ₁ B H P W : ℝ} {K : Set Q}

theorem Increment.low (hi : Increment b q Y t) (hl : Low b q I b.start)
    (hy : I + Y ≤ L) : Low b q L t := by
  intro β hp hb z hz
  have he : ‖path q β z b.start‖ ≤ I := hl β hp hb z hz
  change ‖path q β z t‖ ≤ _
  rw [← add_sub_cancel (path q β z b.start) (path q β z t)]
  exact (norm_add_le _ _).trans ((add_le_add he (hi β hb z hz)).trans hy)

theorem load_nonneg (b : Box) (hm : 0 ≤ M) (hg : 0 ≤ Γ) (hl : 0 ≤ Λ) : 0 ≤ load b M Γ Λ :=
  add_nonneg (mul_nonneg hg (add_nonneg (Hierarchy.vol_pos b (left_mem_Icc.mpr b.time)) hm)) hl

theorem Embeds.transfer {b' : Box} (e : Embeds b C) (hl : b'.lo = b.lo) (hh : b'.hi = b.hi) :
    Embeds b' C := by
  intro t f A
  simpa only [integral,hl,hh] using @e t f A

theorem same_budget {b' : Box} (hl : b'.lo = b.lo) (hh : b'.hi = b.hi) (A M : ℝ) :
    budget b' A M = budget b A M := by rw [budget,budget,hl,hh]

variable (h : Tube b q cut u r R D c₀)
include h

theorem Trial.bound (step : Trial b q cut ν N S M Γ Λ) (hg : 0 ≤ Γ) (hl : 0 ≤ Λ)
    (ht : t ∈ Ico b.start b.stop) (hm : energy b q cut ν N t ≤ M) (hs : sliceSup b q N S t) :
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d ≤ load b M Γ Λ * μ b q t ^ (-((9:ℝ)/10)) := by
  obtain ⟨d,hd,he⟩ := step t ht hm hs
  have hi := Ico_subset_Icc_self ht
  have hp := h.clock.pos t hi
  have hw : 1 ≤ μ b q t ^ (-(9:ℝ)/10) := by
    rw [← Real.rpow_zero (μ b q t)]
    exact Real.rpow_le_rpow_of_exponent_ge hp (h.mu_le_one hi) (by norm_num)
  refine ⟨d,hd,he.trans ?_⟩
  rw [load,← neg_div,add_mul,mul_right_comm Γ (vol b b.start + M)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm)
    (mul_nonneg hg (Real.rpow_pos_of_pos hp _).le)) (le_mul_of_one_le_right hl hw)

variable (g : Recovery.Bounds q.e u r R δ₁ B H P W K)
  (a : Bounds b q cut ν δ c F)
include g a

theorem direct_le (ht : t ∈ Icc b.start b.stop) (hm : energy b q cut ν N t ≤ M) :
    direct b q N t ≤ Hierarchy.constant H P * M :=
  (Hierarchy.compare h a g.test (Hierarchy.on_range h g) N ht).reverse.trans
    (mul_le_mul_of_nonneg_left hm (zero_le_one.trans (Hierarchy.constant_one g.test)))

namespace Embeds
variable (e : Embeds b C) (hC : 0 ≤ C)
include e hC

theorem change (ht : t ∈ Icc b.start b.stop) (hn : 16 ≤ N)
    (hc : ∀ y ∈ Icc b.start b.stop, Collar b q N A y)
    (hm : ∀ y ∈ Icc b.start t, energy b q cut ν N y ≤ M)
    (hy : Time.potential (1/2) (factor b C A (Hierarchy.constant H P * M)) c₀
      (μ b q b.start) ≤ Y) : Increment b q Y t := by
  have ho : ∀ y ∈ Icc b.start t, y ∈ Icc b.start b.stop :=
    fun _ h' => ⟨h'.1,h'.2.trans ht.2⟩
  have hf := factor_nonneg b hC A (Hierarchy.constant H P * M)
  intro β hb z hz
  have hv := e.increment hC h hn (fun y hs => hc y (ho _ hs))
    (fun y hs => direct_le h g a (ho y hs) (hm _ hs)) ht (left_mem_Icc.mpr ht.1) hb hz
  refine hv.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
    (div_nonneg (mul_nonneg zero_le_two hf) h.rate.le)).trans (le_trans (le_of_eq ?_) hy))
  rw [Time.potential,show (1:ℝ)-1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  ring

end Embeds
end MHDFourCusp.MHD.PressureWord.Sobolev
end

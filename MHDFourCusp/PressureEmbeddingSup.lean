import MHDFourCusp.PressureEmbeddingWeight

/-!
# The supremum bounds used by pressure products

Two spatial derivatives after the chosen word suffice. When the
chosen word has at most fourteen letters, the only loss is the
half power from removing the spacing.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open Top (Tube μ)
open Hierarchy (direct sliceSup)

def Low (b : Box) (q : Chart) (L t : ℝ) : Prop :=
  ∀ β : Word, 0 < β.length → β.length ≤ 13 →
    ∀ z ∈ Icc b.lo b.hi, ‖jet β (state q) (event t z)‖ ≤ L

def factor (b : Box) (C A M : ℝ) := C * Real.sqrt (budget b A M)

def constant (b : Box) (C A M L : ℝ) := max 1 (max L (factor b C A M))

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State} {r R D c₀ : ℝ}
  {t A M C L S : ℝ} {N : ℕ} {β : Word} {z : Space}

theorem factor_nonneg (b : Box) (hC : 0 ≤ C) (A M : ℝ) : 0 ≤ factor b C A M :=
  mul_nonneg hC (Real.sqrt_nonneg _)

theorem constant_one (b : Box) (C A M L : ℝ) : 1 ≤ constant b C A M L := le_max_left _ _

namespace Embeds
variable (e : Embeds b C) (h : Tube b q cut u r R D c₀)
include e h

theorem column (ht : t ∈ Icc b.start b.stop) (hc : Collar b q N A t)
    (hm : direct b q N t ≤ M) (hb : 0 < β.length) (hn : β.length + 2 ≤ N)
    (hz : z ∈ Icc b.lo b.hi) :
    ‖jet β (state q) (event t z)‖ ≤ factor b C A M * μ b q t ^ (-Products.loss β) := by
  have he := e.word (fun y hy => (h.smooth t ht y hy).packed) β
    (fun _ hα ha => spatial_bound h ht hc hm hb hn hα ha) hz
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le] at he
  exact he.trans_eq (by rw [factor,mul_assoc,mul_comm (Real.sqrt _)])

theorem slice (ht : t ∈ Icc b.start b.stop) (hc : Collar b q N A t)
    (hm : direct b q N t ≤ M) (hl : Low b q L t) (hs : constant b C A M L ≤ S) :
    sliceSup b q N S t := by
  intro z hz
  refine ⟨(constant_one _ _ _ _ _).trans hs,?_,?_⟩
  · intro β hb hn _
    exact (hl β hb (by norm_num [Weights.sob] at hn;omega) z hz).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans hs)
  · intro β hb hn
    have hp : 0 < β.length := by norm_num [Weights.sob] at hb;omega
    have hμ := h.clock.pos t ht
    have hpow : μ b q t ^ (-Products.loss β) ≤ μ b q t ^ (-Products.highLoss β) :=
      Real.rpow_le_rpow_of_exponent_ge hμ (h.mu_le_one ht) (by unfold Products.highLoss; linarith)
    exact (e.column h ht hc hm hp hn hz).trans (mul_le_mul
      (((le_max_right _ _).trans (le_max_right _ _)).trans hs) hpow
      (Real.rpow_pos_of_pos hμ _).le (zero_le_one.trans ((constant_one _ _ _ _ _).trans hs)))

theorem slice_sup (ht : t ∈ Icc b.start b.stop) (hc : Collar b q N A t)
    (hm : direct b q N t ≤ M) (hl : Low b q L t) :
    sliceSup b q N (constant b C A M L) t :=
  e.slice h ht hc hm hl le_rfl

/-- Unlike the generic embedding, this estimate uses the extra
spacing power on the short strip. Low words keep their ordinary bound. -/
theorem slice_of_short (ht : t ∈ Icc b.start b.stop) (hc : Collar b q N A t)
    (hm : direct b q N t ≤ M) (hl : Low b q L t) (hs : 1 ≤ S) (hL : L ≤ S)
    (hf : factor b C A M * μ b q t ^ ((1:ℝ)/10) ≤ S) :
    sliceSup b q N S t := by
  intro z hz
  refine ⟨hs, ?_, ?_⟩
  · intro β hb hn _
    exact (hl β hb (by norm_num [Weights.sob] at hn; omega) z hz).trans hL
  · intro β hb hn
    have hp : 0 < β.length := by norm_num [Weights.sob] at hb; omega
    have hμ := h.clock.pos t ht
    have hw := mul_le_mul_of_nonneg_right hf (Real.rpow_pos_of_pos hμ (-Products.highLoss β)).le
    rw [mul_assoc, ← Real.rpow_add hμ,
      show (1:ℝ)/10 + -Products.highLoss β = -Products.loss β by
        unfold Products.highLoss; ring] at hw
    exact (e.column h ht hc hm hp hn hz).trans hw

theorem low_time (ht : t ∈ Icc b.start b.stop) (hc : Collar b q N A t)
    (hm : direct b q N t ≤ M) (hn : 16 ≤ N) (hb : β.length ≤ 13)
    (hz : z ∈ Icc b.lo b.hi) :
    ‖jet (none :: β) (state q) (event t z)‖ ≤
      factor b C A M * μ b q t ^ (-(1:ℝ)/2) := by
  have he := e.column h ht hc hm (β := none :: β) (by simp)
    (by rw [List.length_cons];omega) hz
  rwa [loss_half _ (by rw [List.length_cons];omega),← neg_div] at he

end Embeds
end MHDFourCusp.MHD.PressureWord.Sobolev
end

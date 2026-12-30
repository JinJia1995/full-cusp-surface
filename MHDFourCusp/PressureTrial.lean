import MHDFourCusp.PressureClosing

/-!
# A simultaneous bound for the energy and the low derivatives

The initial assumptions concern an entrance slice and a regular
collar. The majorant for each product is proved on the interval
where it is needed by a joint first contact argument.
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


def Collar (b : Box) (q : Chart) (N : ℕ) (j A : ℝ) : Prop :=
  ∀ t ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 ∨ b.slope z ≠ 0 →
    j ≤ q.J (event t z) ∧ ∀ α ∈ Hierarchy.positive N, ‖jet α (state q) (event t z)‖ ≤ A

theorem Collar.sob (h : Collar b q N j A) (ht : t ∈ Icc b.start b.stop) :
    Sobolev.Collar b q N A t :=
  fun α hα z hz hw => (h t ht z hz (.inl hw)).2 α hα

theorem Collar.flux (h : Collar b q N j A) (a : Bounds b q cut ν δ c L)
    (ht : t ∈ Icc b.start b.stop) : CollarData b q cut ν N j A t := by
  intro z hz hw
  obtain ⟨hj,hv⟩ := h t ht z hz (.inr hw)
  exact ⟨hj, LowerTest.small_multiplier a (fun _ hx => hx t ht z hz),hv⟩

namespace Constants
variable (k : Constants q.e u r R D c₀ K δ₁ M H V L S j N)

variable (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
  (h : Tube b q cut u r R D c₀) (a : Bounds b q cut ν δ c L)
  (hs : Recovery.Small b q δ₁) (e : EndSigns b q V) (hc : 0 < c)
  (hj : 0 < J₀) (ht' : 0 ≤ T)
  (p : k.Ready b cut ν c J₀ T)
include g h a hs e hc hj ht' p

variable (hc₁ : Collar b q N j A)
include hc₁

theorem trial (E : ℝ) : Sobolev.Trial b q cut ν N S E (k.coefficient c J₀ T) (k.edgeCost b A) := by
  intro t ht _ ha
  obtain ⟨d,hd,he⟩ := k.differential g h a hs e hc hj ht' p ht ha
    (hc₁.flux a (Ico_subset_Icc_self ht))
  have hw := (Hierarchy.nonneg h a N (Ico_subset_Icc_self ht)).2
  exact ⟨d,hd,(le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hw)).trans he⟩

def highGain (b : Box) (c J₀ T A E : ℝ) :=
  Sobolev.highBound b q c₀ E (k.coefficient c J₀ T) (k.edgeCost b A)



variable (emb : Sobolev.Embeds b O) (hO : 0 ≤ O)
  (hi : Sobolev.Low b q I b.start) (hE : 0 ≤ E)
  (hS : Sobolev.constant b O A (Hierarchy.constant M H * E) Z ≤ S)
include emb hO hi hE hS

theorem fixed (he : energy b q cut ν N b.start + k.highGain b c J₀ T A E < E)
    (hl : I + Sobolev.lowBound b q c₀ O A (Hierarchy.constant M H * E) ≤ Z) :
    ∀ t ∈ Icc b.start b.stop, Sobolev.Improved b q cut ν N S E Z
      (k.highGain b c J₀ T A E) (Sobolev.lowBound b q c₀ O A (Hierarchy.constant M H * E)) t :=
  emb.fixed hO h g a k.order (fun _ ht => hc₁.sob ht) hi hS hE
    (k.coefficient_nonneg g hc hj ht') (k.edgeCost_nonneg _ _)
    (k.trial g h a hs e hc hj ht' p hc₁ E) he hl

theorem scaled {κ ε X Y W : ℝ} (scale : ShortStrip.Scale (μ b q) b.start c₀ W κ ε)
    (hx : 0 ≤ X)
    (hx' : Sobolev.load b E (k.coefficient c J₀ T) (k.edgeCost b A) ≤ X / ε^4)
    (hy : Sobolev.factor b O A (Hierarchy.constant M H * E) ≤ Y)
    (he : energy b q cut ν N b.start + ShortStrip.high W κ X ε < E)
    (hl : I + ShortStrip.low W κ Y ε ≤ Z) :
    ∀ t ∈ Icc b.start b.stop, Sobolev.Improved b q cut ν N S E Z
      (ShortStrip.high W κ X ε) (ShortStrip.low W κ Y ε) t :=
  emb.scaled hO h g a k.order (fun _ ht => hc₁.sob ht) hi hS hE
    (k.coefficient_nonneg g hc hj ht') (k.edgeCost_nonneg _ _)
    (k.trial g h a hs e hc hj ht' p hc₁ E) scale hx hx' hy he hl

end Constants
end MHDFourCusp.MHD.PressureWord.Closing
end

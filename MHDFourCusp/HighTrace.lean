import MHDFourCusp.HighTraceSpatial

/-!
# A uniform trace cost from the ordinary entrance derivatives

The spatial cutoff and the two transverse periods determine the
integral of one. On a tube the weight in each top-order term pays
for the spacing. The slice estimate therefore gives a single direct
energy bound at every time. On the collar we use the same ordinary
derivative bound without the cutoff.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box)
open MHD.CartesianEnergy (bottom top)
open ClockVariation

theorem trace_exponent {n : ℕ} (hn : 32 ≤ n) :
    2 ≤ 9/10 * (n:ℝ) - 6/5 * Weights.s₀ 3 := by
  have h : (32 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num [Weights.s₀,Weights.sob]
  linarith only [h]

theorem trace_direct (δ : ℝ) (hd : 0 < δ) (A : ℝ) (hA : 1 ≤ A) (n : ℕ) (hn : 32 ≤ n) :
    ∃ M > (0:ℝ), ∀ {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ}
      {κ E D c : ℝ}, B.lo = bottom δ → B.hi = top δ → B.χ = cutoff δ →
      Top.Tube B f v rest κ E D c →
      ∀ s ∈ Icc B.start B.stop, Hierarchy.sliceBound B f n A s →
      Hierarchy.direct B f n s ≤ M := by
  let b := ClockVariation.box 1 1 hd
  refine ⟨max A (Hierarchy.input b n A 0),
    (zero_lt_one.trans_le hA).trans_le (le_max_left _ _),?_⟩
  intro B f v κ E D c hl hh hχ ht s hs h
  refine (Hierarchy.slice_input ht hs (trace_exponent hn) h).trans ?_
  unfold Hierarchy.input
  rw [trace_mass (B := B) (b := b) hl hh hχ s 0]
  exact le_max_right _ _

theorem trace_costs (δ : ℝ) (hd : 0 < δ) (A : ℝ) (hA : 1 ≤ A) (n : ℕ) (hn : 32 ≤ n) :
    ∃ M > (0:ℝ), ∃ Y > (0:ℝ), ∀ {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ}
      {κ E D c ε T : ℝ}, Fits ε T δ B → B.χ = cutoff δ →
      Top.Tube B f v rest κ E D c →
      (∀ s ∈ Icc B.start B.stop, Hierarchy.sliceBound B f n A s) →
      (∀ s ∈ Icc B.start B.stop, Hierarchy.direct B f n s ≤ M) ∧
        TerminalTrace.Controlled B f c Y := by
  obtain ⟨M,hM,hm⟩ := trace_direct δ hd A hA n hn
  obtain ⟨Y,hY,hy⟩ := trace_extensions δ hd A M
  refine ⟨M,hM,Y,hY,?_⟩
  intro B f v κ E D c ε T hb hχ ht h
  have hg : ∀ s ∈ Icc B.start B.stop, Hierarchy.direct B f n s ≤ M :=
    fun s hs => hm hb.left hb.right hχ ht s hs (h s hs)
  have ha : ∀ s ∈ Icc B.start B.stop, Sobolev.Collar B f n A s :=
    fun s hs α hα z hz _ => (h s hs α hα z hz).1
  exact ⟨hg,hy hb.left hb.right (by omega : 16 ≤ n) ht ha hg⟩

end MHDFourCusp.Terminal.EntranceCell
end

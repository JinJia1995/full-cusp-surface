import MHDFourCusp.SmallOrderData
import MHDFourCusp.PressureTracePrefix
import MHDFourCusp.PressureEntryCost

/-!
# One spatial embedding constant on every regular time interval

The side lengths of the cylinder are fixed by the pressure radius δ.
Both the embedding and the factor in the time modulus use only the
spatial rectangle. The integral of the cutoff squared is also fixed
once the cutoff is chosen.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box)
open MHD.CartesianEnergy (bottom top)
open ClockVariation

theorem trace_spatial {B b : Box} {C : ℝ} (hl : B.lo = b.lo) (hh : B.hi = b.hi)
    (h : Sobolev.Embeds b C) : Sobolev.Embeds B C := by
  unfold Sobolev.Embeds Sobolev.integral
  rw [hl,hh]
  exact h

theorem trace_mass {B b : Box} (hl : B.lo = b.lo) (hh : B.hi = b.hi)
    (hχ : B.χ = b.χ) (s t : ℝ) :
    B.mass (fun _ => 1) s = b.mass (fun _ => 1) t := by
  unfold Box.mass Box.weight
  rw [hl,hh,hχ]

theorem trace_factor (δ : ℝ) (hd : 0 < δ) (A M : ℝ) :
    ∃ C ≥ (0 : ℝ), ∃ Y > (0 : ℝ), ∀ {B : Box},
      B.lo = bottom δ → B.hi = top δ →
      Sobolev.Embeds B C ∧ Sobolev.factor B C A M ≤ Y := by
  let b := ClockVariation.box 1 1 hd
  have hw : b.lo 0 < b.hi 0 := by
    change -δ < δ
    exact neg_lt_self hd
  obtain ⟨C,hC,h⟩ := Sobolev.embedding hw
  refine ⟨C,hC,max 1 (Sobolev.factor b C A M),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro B hl hh
  refine ⟨trace_spatial (b := b) hl hh h,?_⟩
  have eq : Sobolev.factor B C A M = Sobolev.factor b C A M := by
    unfold Sobolev.factor Sobolev.budget
    rw [hl,hh]
    rfl
  exact eq.trans_le (le_max_right _ _)

/-- The direct and collar bounds may come from an extension argument.
The two endpoints of the time interval are unrestricted. -/
theorem trace_extensions (δ : ℝ) (hd : 0 < δ) (A M : ℝ) :
    ∃ Y > (0 : ℝ), ∀ {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ}
      {κ E D c : ℝ} {n : ℕ}, B.lo = bottom δ → B.hi = top δ → 16 ≤ n →
      Top.Tube B f v rest κ E D c →
      (∀ s ∈ Icc B.start B.stop, Sobolev.Collar B f n A s) →
      (∀ s ∈ Icc B.start B.stop, Hierarchy.direct B f n s ≤ M) →
      TerminalTrace.Controlled B f c Y := by
  obtain ⟨C,hC,Y,hY,h⟩ := trace_factor δ hd A M
  refine ⟨Y,hY,?_⟩
  intro B f v κ E D c n hl hh hn ht ha hm
  obtain ⟨he,hf⟩ := h hl hh
  exact ⟨v,rest,κ,E,D,A,M,C,n,ht,hn,he,hC,ha,hm,hf⟩

end MHDFourCusp.Terminal.EntranceCell
end

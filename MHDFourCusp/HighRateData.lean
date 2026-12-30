import MHDFourCusp.HighRateFormation

/-!
# Quantifiers in the conditional formation theorem

Fix the derivative order first. The incoming costs and the
perturbation scale do not depend on the collar and energy budgets
of a possible extension. Only the smallness threshold for the
amplitude and the timing constant may depend on those budgets.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Filter Set Topology
open MHD
open OrderChoice (Setup)

def AllOrders (p : Setup) :=
  ∀ n ≥ p.n₀, ∃ A W X : Family → ℝ, (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i) ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
      ∀ A₀ M₀ : Family → ℝ, ∃ Y : Family → ℝ, (∀ i, 0 < Y i) ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), OrderedFormation p n N q ε F p₀ P A W X A₀ M₀ Y

theorem all_orders (p : Setup) (h : p.all_orders) : AllOrders p := by
  intro n hn
  have hs := (p.order .leftFast).size.trans hn
  obtain ⟨A,W,X,hw,h₀⟩ := h n hn
  refine ⟨A,W,X,hw,?_⟩
  intro N hN q hq
  obtain ⟨F,p₀,P,hF,hP,h₁⟩ := h₀ N hN q hq
  refine ⟨F,p₀,P,hF,hP,?_⟩
  intro A₀ M₀
  obtain ⟨Y,hY,hc⟩ := criteria p A₀ M₀
  refine ⟨Y,hY,?_⟩
  filter_upwards [h₁,hc,Ioo_mem_nhdsGT PlaneEndpoint.gap_pos,
    Ioo_mem_nhdsGT zero_lt_one] with ε hh hr hg hu
  exact formation hh (by omega) (by omega) hY hu.2.le hg.2 hr

theorem four_from_slices : ∃ p : Setup, AllOrders p := by
  obtain ⟨p,h⟩ := OrderChoice.Setup.high_from_data
  exact ⟨p,all_orders p h⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end

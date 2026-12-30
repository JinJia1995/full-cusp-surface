import MHDFourCusp.GeneralSideBall

/-!
# A common smaller width for the four pencils after choosing the orders
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open CartesianEnergy
open scoped ContDiff
open Cusp.FullBoundary
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {b : I → ℝ} {φ : I → ℝ → State} {a τ : I → Family → ℝ} {D : ℝ}

open General.Entry.Sample (Atlas atlas_exists Levels)
open PressureWord.Top.Joint.EntryEnergy (FamilyBounds Measurements Realizes uniform_costs)
open PressureWord.Top.Joint.Fiber (PencilBounds)
variable {d : PlaneBounds} {B J B₁ J₁ w₁ P₀ ρ σ : ℝ}
  {s : Atlas d B₁ J₁ P₀} {m N k M q : ℕ}

theorem measure_at (h : Levels s m N) (B : ℝ) (hJ : 1 < J)
    (hr : 0 < ρ) (safe : Slab.Safe ρ) (hσ : 0 < σ)
    (hk : 2*N+8 ≤ k) (hM : 2*N+7 ≤ M) (hn : 51*(2*N+8)+3 ≤ q)
    {W : Family → PencilBounds → ℝ → ℝ → Prop}
    (ev : ∀ i u r, 0 < r → ∀ᶠ ε in 𝓝[>] (0:ℝ), W i u r ε) :
    ∃ δ < σ/2, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ β ∈ fields,
      ∃ b : FamilyBounds β, (∀ i, W i (b.data i) (b.r i) ε) ∧
        Realizes b δ B J ρ B₁ J₁ d M k q m ε := by
  have levels := h.order
  obtain ⟨δ,⟨a⟩,hd⟩ := ((uniform_costs h B hJ hr safe hk hM hn).and
    (Ioo_mem_nhdsGT (half_pos hσ))).exists
  obtain ⟨data⟩ := a.measure hJ (by omega) (by omega) (by omega)
  exact ⟨δ,hd.2,data.realizes ev⟩

theorem pick_width (hJ : 1 < J) (h₁ : 1 < J₁) {Q : ℝ → ℝ → Prop}
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ σ ∈ Ioo (0:ℝ)
      (min (pressureWidth J r) (pressureWidth J₁ r)), Q r σ) :
    ∃ r σ, 0 < σ ∧ Q r σ := by
  obtain ⟨r,get,hr⟩ := (h.and self_mem_nhdsWithin).exists
  have a : 0 < r := hr
  have b : 0 < min (pressureWidth J r) (pressureWidth J₁ r) := by
    unfold pressureWidth
    have := lt_trans zero_lt_one hJ
    have := lt_trans zero_lt_one h₁
    positivity
  obtain ⟨σ,pos,cap⟩ := exists_between b
  exact ⟨r,σ,pos,get _ ⟨pos,cap⟩⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.measure_at
#print axioms MHDFourCusp.MHD.General.Comparison.pick_width

import MHDFourCusp.ClockVariationProfile

/-! # The periodic cells and the shrinking entrance aperture -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp Set Filter Topology

def bottom (L : ℝ) : (Strip.Point 2) := Fin.cases (-L) (fun _ => 0)
def top (L : ℝ) : (Strip.Point 2) := Fin.cases L (fun _ => 2*Real.pi)
def cell (L : ℝ) := Icc (bottom L) (top L)
def cylinder : Set (Strip.Point 2) := {z | ∀ i : Fin 2, z i.succ ∈ Icc 0 (2*Real.pi)}

variable {L : ℝ} {z : (Strip.Point 2)}

@[simp] theorem bottom_zero (L : ℝ) : bottom L 0 = -L := by simp [bottom]
@[simp] theorem top_zero (L : ℝ) : top L 0 = L := by simp [top]
@[simp] theorem bottom_y (L : ℝ) (i : Fin 2) : bottom L i.succ = 0 := by simp [bottom]
@[simp] theorem top_y (L : ℝ) (i : Fin 2) : top L i.succ = 2*Real.pi := by simp [top]

theorem mem_cell : z ∈ cell L ↔ |z 0| ≤ L ∧ z ∈ cylinder := by
  rw [abs_le]
  constructor
  · intro h
    exact ⟨⟨by simpa using h.1 0,by simpa using h.2 0⟩,fun i =>
      ⟨by simpa using h.1 i.succ,by simpa using h.2 i.succ⟩⟩
  · rintro ⟨h,hz⟩
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simpa using h.1
      | succ j => simpa using (hz j).1
    · intro i
      cases i using Fin.cases with
      | zero => simpa using h.2
      | succ j => simpa using (hz j).2

theorem ordered (h : 0 ≤ L) : bottom L ≤ top L := by
  intro i
  cases i using Fin.cases with
  | zero => rw [bottom_zero,top_zero]; linarith only [h]
  | succ i => rw [bottom_y,top_y]; positivity

theorem cell_subset (L : ℝ) : cell L ⊆ cylinder := fun _ h => (mem_cell.mp h).2

theorem cells : Monotone cell := fun _ _ h _ hz =>
  mem_cell.mpr ⟨(mem_cell.mp hz).1.trans h,cell_subset _ hz⟩

/-- A small spacing on the original face forces the same label
strictly inside a cell of aperture Δ ε². No uniqueness or
differentiability of the minimizing label is used. -/
theorem narrow_labels {Δ a d H : ℝ} (hΔ : 0 < Δ) (ha : 0 < a) (hd : 0 < d) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Δ*ε^2 ≤ d ∧
      ∀ z ∈ cell d, a*(z 0)^2 ≤ H*ε^51 → z ∈ cell (Δ*ε^2) := by
  have h₁ : ∀ᶠ ε : ℝ in 𝓝 0, Δ*ε^2 < d :=
    (show ContinuousAt (fun x : ℝ => Δ*x^2) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using hd)
  have h₂ : ∀ᶠ ε : ℝ in 𝓝 0, H*ε^47 < a*Δ^2 :=
    (show ContinuousAt (fun x : ℝ => H*x^47) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using mul_pos ha (pow_pos hΔ 2))
  filter_upwards [self_mem_nhdsWithin,h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds] with ε he hwidth hmargin
  change 0 < ε at he
  refine ⟨hwidth.le,fun z hz h => mem_cell.mpr ⟨?_,cell_subset d hz⟩⟩
  have hq : a*(z 0)^2 ≤ a*(Δ*ε^2)^2 := h.trans (by
    have hh := mul_le_mul_of_nonneg_right hmargin.le (pow_nonneg he.le 4)
    linarith only [hh])
  have hsq := le_of_mul_le_mul_left hq ha
  rw [← sq_abs] at hsq
  exact le_of_sq_le_sq hsq (by positivity)

/-- The cap can be tested after restriction, with the same witness.
All pointwise incoming data can be restricted at the same time. -/
theorem narrow_face {Δ a d H : ℝ} (hΔ : 0 < Δ) (ha : 0 < a) (hd : 0 < d) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ J : Strip.Point 2 → ℝ,
      (∀ z ∈ cell d, a*(z 0)^2 ≤ J z) →
      (∃ z ∈ cell d, J z ≤ H*ε^51) →
      cell (Δ*ε^2) ⊆ cell d ∧
      (∃ z ∈ cell (Δ*ε^2), J z ≤ H*ε^51) ∧
      sInf (J '' cell (Δ*ε^2)) = sInf (J '' cell d) := by
  filter_upwards [narrow_labels (H := H) hΔ ha hd] with ε hε
  intro J hf hlow
  obtain ⟨z,hz,hz'⟩ := hlow
  have sub := cells hε.1
  have hz₀ := hε.2 z hz ((hf z hz).trans hz')
  have low : BddBelow (J '' cell d) := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (mul_nonneg ha.le (sq_nonneg _)).trans (hf y hy)
  have low' := low.mono (image_mono sub)
  refine ⟨sub,⟨z,hz₀,hz'⟩,le_antisymm (le_csInf ⟨J z,z,hz,rfl⟩ ?_)
    (le_csInf ⟨J z,z,hz₀,rfl⟩ fun y hy => csInf_le low (image_mono sub hy))⟩
  rintro _ ⟨y,hy,rfl⟩
  rcases le_total (J z) (J y) with h | h
  · exact (csInf_le low' ⟨z,hz₀,rfl⟩).trans h
  · exact csInf_le low' ⟨y,hε.2 y hy ((hf y hy).trans (h.trans hz')),rfl⟩

end MHDFourCusp.MHD.CartesianEnergy
end

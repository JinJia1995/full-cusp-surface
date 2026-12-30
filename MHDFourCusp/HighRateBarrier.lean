import MHDFourCusp.FourTerminal

/-!
# A first contact argument on a whole transverse cell

If a continuous field can first leave an open set, minimize the
time over all bad pairs of times and labels. Every label still
satisfies the closed condition at that time by continuity from
the left. An improvement on closed prefixes rules this out. No
choice of a distinguished label is needed.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Filter Set Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event vec)
open MHD.PressureWord.Top (dJ Tube)
open scoped ContDiff

namespace Compression
theorem first_contact {X E : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace E]
    {a b : ℝ} {U K : Set E} {F : ℝ → X → E}
    (hc : ContinuousOn (fun z : ℝ × X => F z.1 z.2) (Icc a b ×ˢ univ))
    (ho : IsOpen U) (hk : IsClosed K) (hsub : U ⊆ K)
    (h₀ : ∀ x, F a x ∈ U)
    (improve : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, ∀ y, F s y ∈ K) → ∀ x, F t x ∈ U) :
    ∀ t ∈ Icc a b, ∀ x, F t x ∈ U := by
  intro t ht x
  by_contra hn
  let bad := (fun z : ℝ × X => F z.1 z.2) ⁻¹' Uᶜ ∩ (Icc a b ×ˢ univ)
  have hbad : IsCompact bad := by
    obtain ⟨V,hV,he⟩ := continuousOn_iff_isClosed.mp hc _ ho.isClosed_compl
    unfold bad
    rw [he]
    exact (isCompact_Icc.prod isCompact_univ).inter_left hV
  have hne : bad.Nonempty := ⟨(t,x),hn,ht,mem_univ _⟩
  obtain ⟨⟨u,z⟩,⟨hz,hu,_⟩,hmin⟩ := hbad.exists_isMinOn hne continuous_fst.continuousOn
  change u ∈ Icc a b at hu
  change F u z ∉ U at hz
  have hlt : a < u := hu.1.lt_of_ne (fun he => hz (he ▸ h₀ z))
  have before (s : ℝ) (hs : s ∈ Ico a u) (y : X) : F s y ∈ U := by
    by_contra hh
    have he : (s,y) ∈ bad := ⟨hh,⟨hs.1,hs.2.le.trans hu.2⟩,mem_univ _⟩
    exact not_le.mpr hs.2 (hmin he)
  apply hz
  refine improve u hu ?_ z
  intro s hs y
  rcases hs.2.eq_or_lt with rfl | he
  · have hf : ContinuousOn (fun w => F w y) (Icc a b) :=
      hc.comp (continuous_id.prodMk (continuous_const (y := y))).continuousOn
        (fun _ hw => ⟨hw,mem_univ _⟩)
    have htend : Tendsto (fun t => F t y) (𝓝[<] s) (𝓝 (F s y)) :=
      (hf s hu).mono_of_mem_nhdsWithin
        (mem_of_superset (Ico_mem_nhdsLT hlt) (fun _ hw => ⟨hw.1,hw.2.le.trans hu.2⟩))
    apply hk.mem_of_tendsto htend
    filter_upwards [Ico_mem_nhdsLT hlt] with w hw using hsub (before w hw y)
  exact hsub (before s ⟨hs.1,he⟩ y)

variable {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {c : ℝ}

def band (c : ℝ) := Icc c ((1+1/20)*c)
def inside (c : ℝ) := Ioo c ((1+1/20)*c)

theorem strict (h : Strip B f v)
    (h₀ : ∀ z ∈ Icc B.lo B.hi, -dJ f (event B.start z) .t ∈ inside c)
    (improve : ∀ t ∈ Icc B.start B.stop,
      (∀ s ∈ Icc B.start t, ∀ y ∈ Icc B.lo B.hi, -dJ f (event s y) .t ∈ band c) →
      ∀ z ∈ Icc B.lo B.hi, -dJ f (event t z) .t ∈ inside c) :
    B.On (fun x => -dJ f x .t ∈ inside c) := by
  obtain ⟨J,D,hD,he⟩ := h.spacing_extension
  have h₁ : ∀ z, -D B.start z ∈ inside c := by
    intro z
    rw [(he _ (left_mem_Icc.mpr B.time) z).2]
    exact h₀ z z.property
  have h₂ := first_contact (F := fun t z => -D t z) (U := inside c) (K := band c)
    hD.speed.neg.continuousOn isOpen_Ioo isClosed_Icc Ioo_subset_Icc_self h₁
    (b := B.stop) (by
      intro t ht hh z
      dsimp only
      rw [(he t ht z).2]
      refine improve t ht ?_ z z.property
      intro s hs y hy
      have hr := hh s hs ⟨y,hy⟩
      dsimp only at hr
      rw [(he s ⟨hs.1,hs.2.trans ht.2⟩ _).2] at hr
      exact hr)
  intro s hs y hy
  have hb := h₂ s hs ⟨y,hy⟩
  dsimp only at hb
  rw [(he s hs _).2] at hb
  exact hb

end Compression
end MHDFourCusp.Terminal.EntranceCell
end

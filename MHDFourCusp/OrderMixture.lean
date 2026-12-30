import MHDFourCusp.OrderSites

/-!
# Finite superpositions on disjoint localization intervals
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

variable {I : Family → Set ℝ} {a : Family → ℝ} {i j : Family} {x : ℝ}
variable (l : Layout I a)

def Layout.mix (w : Family → ℝ) (x : ℝ) := ∑ i, w i * l.piece i x

theorem Layout.mix_smooth (w : Family → ℝ) : ContDiff ℝ ∞ (l.mix w) :=
  ContDiff.sum (fun i _ => contDiff_const.mul (l.piece_smooth i))

theorem Layout.mix_here (w : Family → ℝ) (h : x ∈ I i) :
    l.mix w =ᶠ[𝓝 x] fun t => w i * l.piece i t := by
  have hn : ∀ᶠ t in 𝓝 x, ∀ j, j ≠ i → l.piece j t = 0 := by
    rw [eventually_all]
    intro j
    by_cases he : j = i
    · exact Eventually.of_forall fun _ h => (h he).elim
    have out := disjoint_left.mp (l.disjoint i j (Ne.symm he)) h
    filter_upwards [l.off out] with t ht _ using ht
  filter_upwards [hn] with t ht
  rw [mix,Finset.sum_eq_single i (fun j _ hji => by rw [ht j hji,mul_zero])
    (fun hi => (hi (Finset.mem_univ i)).elim)]

theorem Layout.mix_at_center (w : Family → ℝ) (i : Family) :
    l.mix w (a i) = 0 := by
  rw [(l.mix_here w (l.center i)).eq_of_nhds,l.piece_zero,mul_zero]

theorem Layout.mix_off (w : Family → ℝ) (h : x ∉ ⋃ i, I i) :
    l.mix w =ᶠ[𝓝 x] fun _ => 0 := by
  have hn : ∀ᶠ t in 𝓝 x, ∀ i, l.piece i t = 0 :=
    eventually_all.mpr (fun i => l.off (fun hx => h (mem_iUnion.mpr ⟨i,hx⟩)))
  filter_upwards [hn] with t ht
  simp [mix,ht]

theorem Layout.mix_support (w : Family → ℝ) : tsupport (l.mix w) ⊆ ⋃ i, I i := by
  intro t ht
  by_contra h
  have hn := l.mix_off w h
  exact (mem_closure_iff_frequently.mp ht) (hn.mono fun z hz hx => hx hz)

theorem Layout.mix_compact (w : Family → ℝ) : HasCompactSupport (l.mix w) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-1:ℝ) 1) isCompact_Icc
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (l.mix_support w (subset_closure hx))
  exact Ioo_subset_Icc_self (l.bounded i hi)

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.mix_smooth
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.mix_here
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.mix_at_center
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.mix_off
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.mix_support
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.mix_compact

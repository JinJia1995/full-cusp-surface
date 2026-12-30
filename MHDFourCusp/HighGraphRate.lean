import MHDFourCusp.HighGraph

/-!
# Differentiation of the centered label identity

Both graphs have the same label row after dilation. We differentiate
the equation as a germ, with no extension of the fields away from the
physical point. The normal identity yields the reciprocal first.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology FromGraph
open MHD
open MHD.PressureWord (Point normalIndex sideIndex step)
open MHD.PressureRows (label db SpatialJet)
open Cartesian (e)
open scoped ContDiff

variable {i : Family} {V : Point → State × State} {Φ : Point → ℝ}

theorem graph_rate (hΦ : ContDiffAt ℝ ∞ Φ 0)
    (hV : ContDiffAt ℝ ∞ V 0) (h0 : graphMap e normalIndex label Φ 0 = 0)
    (hg : ∀ᶠ z in 𝓝 (0:Point),
      (symbols i).ℓ (V (graphMap e normalIndex label Φ z)) = label z)
    (k : PressureWord.Index) :
    step k Φ =ᶠ[𝓝 0] phiRate normalIndex label e (symbols i) k ∘
      (physicalJet e V ∘ graphMap e normalIndex label Φ) := by
  let G := graphMap e normalIndex label Φ
  have ht : Tendsto G (𝓝 0) (𝓝 0) := by
    have h := (graphMap_deriv e normalIndex label (hΦ.differentiableAt
      (by simp))).continuousAt.tendsto
    rw [h0] at h
    exact h
  have hl : (symbols i).ℓ ∘ V ∘ G =ᶠ[𝓝 0] label := hg
  filter_upwards [hl.eventuallyEq_nhds,Entry.diff_near hΦ,ht.eventually (Entry.diff_near hV)]
    with z hz hd hu
  have hG := graphMap_deriv e normalIndex label hd
  have eq := (((symbols i).ℓ.hasFDerivAt.comp z
    (hu.hasFDerivAt.comp z hG)).congr_of_eventuallyEq hz.symm).unique label.hasFDerivAt
  have hdir (j : PressureWord.Index) :
      (symbols i).ℓ (step j V (G z)) +
        (step j Φ z - label (e j)) * (symbols i).ℓ (step normalIndex V (G z)) =
        label (e j) := by
    have hj : (symbols i).ℓ (fderiv ℝ V (G z)
        (e j + (step j Φ z - label (e j)) • e normalIndex)) = label (e j) :=
      DFunLike.congr_fun eq (e j)
    rw [map_add,map_smul,map_add,map_smul,smul_eq_mul] at hj
    exact hj
  have hn := hdir normalIndex
  have hb : label (e normalIndex) = 1 := PressureRows.label_b
  rw [hb,sub_mul,one_mul,← add_sub_assoc,add_comm,add_sub_cancel_right] at hn
  change step k Φ z = label (e k) + (label (e k) - (symbols i).ℓ (step k V (G z))) /
    (symbols i).ℓ (step normalIndex V (G z))
  rw [← sub_eq_iff_eq_add',eq_div_iff (right_ne_zero_of_mul_eq_one hn)]
  exact eq_sub_iff_add_eq'.mpr (hdir k)

end MHDFourCusp.Terminal.EntranceCell.Dilation
end

import MHDFourCusp.TiltedUnique
import FullCuspLocalBox

/-!
# Comparison when only one solution has a compact range

For a fixed target point choose a backward box in the graph clock.
Its speed comes from the first solution. The second solution only needs
to lie in the open hyperbolic domain on that box.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphStep
open Cusp FullShear PressureEnergy CartesianEnergy Set
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R : ℝ → ℝ} {δ : ℝ} {U V : Field} {z : Point}
  {J : Set Aux} {K : Set State}

private def physical := FullClock.physicalProblem op trans form domain base

theorem OnBand.at_encoded (a : OnBand R δ J U) (hR : ContDiff ℝ ∞ R) (hs : J ⊆ domain)
    (h : clock z ∈ Icc 0 δ) : encode R U z ∈ J ∧
      ContDiffAt ℝ 1 (encode R U) z ∧ Cartesian.equation op trans (encode R U) z := by
  have hz := (shift_band R δ z).mpr h
  have hv := a.values _ hz
  rw [shift_axis] at hv
  exact ⟨hv,(encode_smooth hR a.smooth.contDiffAt).of_le (by decide),
    encode_solves hR a.smooth.contDiffAt (hs hv) (a.equation _ hz)⟩

theorem forward_unique_one_compact (hR : ContDiff ℝ ∞ R) (hj : IsCompact J)
    (hs : J ⊆ domain) (u : OnBand R δ J U) (v : OnBand R δ domain V)
    (h : SameTrace R U V) : EqOn U V (band R δ) := by
  obtain ⟨ν,hν,speed⟩ := FullBoundary.fixed_speed (Q := physical) symmetric hj hs
  have equal (p : Point) (ht : clock p ∈ Icc 0 δ) : encode R U p = encode R V p := by
    rcases ht.1.eq_or_lt with e|e
    · exact h.encoded _ e.symm
    let x := fun i : Fin 3 => FullAtlas.Overlap.π i p
    refine FullRestart.slab_compare (U := encode R U) (V := encode R V)
      (l := fun i => x i - ν*clock p - 1) (r := fun i => x i + ν*clock p + 1)
      symmetric hν speed (p := p) e ?_ ?_
    · intro i
      change x i - ν*clock p - 1 + ν*clock p < x i ∧ x i < x i + ν*clock p + 1 - ν*clock p
      constructor <;> linarith
    · intro q hq
      have htq : clock q ∈ Icc 0 δ := ⟨hq.1.1,hq.1.2.trans ht.2⟩
      obtain ⟨a,b,c⟩ := u.at_encoded hR hs htq
      obtain ⟨d,f,g⟩ := v.at_encoded hR (Subset.refl _) htq
      exact ⟨a,hs a,d,b,f,c,g,h.encoded q⟩
  intro z hz
  have ht : clock (shift (-R) z) ∈ Icc 0 δ := by
    rw [shift_clock,Pi.neg_apply,← sub_eq_add_neg]
    exact hz
  have eq := congrArg (Aug.physical (E := State) (W := ℝ)) (equal _ ht)
  simpa only [encode,Aug.physical_pair,neg_shift] using eq

theorem glue_one_compact (hR : ContDiff ℝ ∞ R) (hd : 0 < δ) (hj : IsCompact J)
    (hs : J ⊆ domain) (u : OnBand R δ J U) (v : OnBand R δ domain V)
    (h : SameTrace R U V) :
    ∃ F : Field, ContDiff ℝ ∞ F ∧ periodic F ∧
      (∀ z, clock z ≤ R (axis z) + δ → F z = U z) ∧ (∀ z, R (axis z) ≤ clock z → F z = V z) := by
  have he := forward_unique_one_compact hR hj hs u v h
  exact ⟨paste R δ U V,paste_smooth hR.continuous hd he u.smooth v.smooth,
    paste_periodic _ _ u.periods v.periods,fun _ => paste_left hd he,fun _ => paste_right hd he⟩

end MHDFourCusp.MHD.GraphStep


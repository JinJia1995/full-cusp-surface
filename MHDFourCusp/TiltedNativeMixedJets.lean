import MHDFourCusp.TiltedNativePointwise
import MHDFourCusp.TiltedCartesianTraceWords
import MHDFourCusp.CollarJetAlgebra

/-! The actual augmented MHD equation controls clock derivatives of
the low spatial jets uniformly on the compact restart range. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullShear Set Filter
open Divergence (Point)
open PressureWord (Index Word jet step jet_add)
open PressureWord.Ordinary (Bound SmoothJetBound)
open PressureWord.Ordinary.CoreTrace (spatial_event_words)
open scoped ContDiff Topology

private abbrev es (j : Fin 3) : Space := Pi.single j 1

private def mat : Fin 3 → Aux → Aux →L[ℝ] Aux := Fin.cases op trans

private theorem mat_smooth {w : Aux} (hw : w ∈ domain) (i : Fin 3) :
    ContDiffAt ℝ ∞ (mat i) w := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact symmetric.longitudinal w hw
  · exact symmetric.transverse j w hw

theorem uniform_native_low_mixed {I : Type} {J : Set Aux}
    (hJ : IsCompact J) (hdom : J ⊆ domain) (B r : ℝ) (hB : 0 ≤ B)
    (R : I → Space → ℝ) (g : I → Datum) (F : I → Extended) (z : I → Point)
    (hStep : ∀ i, Step J r B (R i) (g i) (F i))
    (hTime : ∀ i, |clock (z i)| < r) :
    ∃ C ≥ (0:ℝ), ∀ i (α : Word), α.length ≤ 3 → ‖jet α (F i) (z i)‖ ≤ C := by
  let basePair : Aux := Aug.pair rest 0
  obtain ⟨A,hA,embed⟩ := uniform_step_spatial_three
  have smooth (i : I) : ContDiffAt ℝ ∞ (F i) (z i) := (hStep i).smooth.contDiffAt
  have hState (i : I) : F i (z i) ∈ J := step_values (hStep i) (hTime i).le
  have hEquation (i : I) : step none (F i) =ᶠ[𝓝 (z i)]
      fun p => - ∑ j, mat j (F i p) (step (some j) (F i) p) := by
    have hop : IsOpen {p : Point | |clock p| < r} :=
      isOpen_lt (continuous_apply (none : Option (Fin 3))).abs continuous_const
    filter_upwards [hop.mem_nhds (hTime i)] with p hp
    have h := step_equation (hStep i) hp
    unfold Cartesian.equation at h
    rw [Fin.sum_univ_succ]
    exact eq_neg_of_add_eq_zero_left (by simpa only [← add_assoc] using h)
  have spatial (α : Word) (hna : none ∉ α) (hlen : α.length ≤ 3) :
      PressureWord.Ordinary.Bound (fun i : I => jet α (F i) (z i)) := by
    obtain ⟨β,hβ,rfl⟩ := Cartesian.spatial_letters 3 α
      (Cell.mem_spatialWords.mpr ⟨hlen,hna⟩)
    have hDiff : PressureWord.Ordinary.Bound (fun i => jet (β.map some) (fun p => F i p-basePair) (z i)) := by
      refine ⟨A*Real.sqrt B,mul_nonneg hA (Real.sqrt_nonneg _),fun i => ?_⟩
      let s := clock (z i)
      let x := Cartesian.spaceProj 2 (z i)
      have he : event s x = z i := event_of_point _
      have ht : s ∈ Icc (-r) r := ⟨(abs_lt.mp (hTime i)).1.le,(abs_lt.mp (hTime i)).2.le⟩
      have hd : ContDiffAt ℝ ∞ (fun p => F i p-basePair) (event s x) := by
        rw [he]
        exact (smooth i).sub contDiffAt_const
      change ‖jet (β.map some) (fun p => F i p-basePair) (z i)‖ ≤ _
      rw [← he,← spatial_event_words hd]
      exact embed J r B (R i) (g i) (F i) hB (hStep i) s ht x β hβ
    have hConst : SmoothJetBound z 3 (fun _ _ => basePair) := SmoothJetBound.const basePair
    refine (hDiff.add (hConst.2 (β.map some) (by simpa using hβ))).congr fun i => ?_
    have hAdd := jet_add ((smooth i).sub (contDiffAt_const (c := basePair)))
      (contDiffAt_const (c := basePair)) (β.map some)
    rw [← hAdd]
    congr 1
    funext p
    exact sub_add_cancel _ _
  have hAll := PressureWord.Ordinary.all hJ hState smooth mat (fun i w hw => mat_smooth (hdom hw) i)
    hEquation spatial 3
  have hs : SmoothJetBound z 3 F := ⟨smooth,fun α ha => hAll α
    ((List.count_le_length (a := none) (l := α)).trans ha) ha⟩
  obtain ⟨C,hC,hBound⟩ := hs.all_words
  exact ⟨C,hC,fun i α hα => hBound α hα i⟩

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_native_low_mixed


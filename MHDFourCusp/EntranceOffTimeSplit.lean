import MHDFourCusp.EntranceOffTimeInterceptActual

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy)
open scoped ContDiff

/-- Differentiate the actual fine time column in the selected direction,
holding its input fixed. The formula is used with the replacement word
in a spatial singleton; it has no division by the physical spacing. -/
theorem entrance_fine_time_direction_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (i : Index) (w : Q)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ j : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let a := fun y (j : Axis) => t y * D (dy j) g y
    let P := entrancePressureOperator q t d₀ g
    let J := fun y => (z y).2.1.1
    let C := fun y => actualTimeSlope q.e (z y) (g y) (a y) w
    let B := fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w
    fine (step i P x (Pi.single none w)) =
      step i J x • C x + J x • step i C x + step i B x := by
  intro F z a P J C B
  let v := Cartesian.e i
  let L := fun r : ℝ => x + r • v
  have hL : HasDerivAt L v 0 := by
    simpa only [L, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hL0 : L 0 = x := by simp [L]
  have along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Point → E) (hf : DifferentiableAt ℝ f x) :
      HasDerivAt (f ∘ L) (step i f x) 0 := by
    have hd : HasFDerivAt f (fderiv ℝ f x) (L 0) := by
      simpa only [hL0] using hf.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hL
  have hJ : DifferentiableAt ℝ J x := hz.snd.fst.fst.differentiableAt (by simp)
  obtain ⟨hC,hB⟩ := entrance_time_remainder_smooth q t d₀ g x w h hz hg hn ha
  have hP := (entrance_pressure_operator_smooth q t d₀ g x h hz hg hn ha).differentiableAt (by simp)
  have hx := actual_time_fine_line_split q.e (z ∘ L) (g ∘ L) (a ∘ L) w
    (along J hJ) (along C (hC.differentiableAt (by simp))) (along B (hB.differentiableAt (by simp)))
  let input : Grad Q := Pi.single (none : Index) w
  let ev := fine.comp (ContinuousLinearMap.apply ℝ Rows input)
  have he := ev.hasFDerivAt.comp_hasDerivAt 0 (along P hP)
  have hh := he.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun r => (entrance_fine_time_value q t d₀ g (L r) w).symm)
  have hEq := hh.unique hx
  simp only [Function.comp_apply, hL0] at hEq
  exact hEq

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_fine_time_direction_split

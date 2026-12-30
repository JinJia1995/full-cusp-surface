import MHDFourCusp.TiltedRawClockInput

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db)
open Divergence (dt)
open scoped ContDiff

/-- Convert only the first jets used in the physical Piola defect.
The inverse lapse comes from the time derivative alone. No spacing
inverse enters the conversion. -/
theorem native_first_jets_from_pulled
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (P G G₁ : ℝ) (hinv : |(g x)⁻¹| ≤ G) (hsl : ∀ i : Axis, |rawClockSlope t g x i| ≤ G₁)
    (htU : ‖D dt (q.U ∘ affineClock t d₀ g) x‖ ≤ P)
    (hbU : ‖D db (q.U ∘ affineClock t d₀ g) x‖ ≤ P)
    (hyU : ∀ i : Axis, ‖D (dy i) (q.U ∘ affineClock t d₀ g) x‖ ≤ P) :
    let p := affineClock t d₀ g x
    ‖D dt q.U p‖ ≤ G*P ∧ ‖D db q.U p‖ ≤ P ∧
      (∀ i : Axis, ‖D (dy i) q.U p‖ ≤ (1+G₁)*P) := by
  let F := affineClock t d₀ g
  have hU (i : Axis) := PressureRows.entrance_clock_native_gradient t dt db (dy i) d₀ g x
    q.U (q.U ∘ F) ht hb (hy i) hg h0 hgb hn (h.U.differentiableAt (by simp)) EventuallyEq.rfl
  have hP : 0 ≤ P := (norm_nonneg _).trans htU
  have hG : 0 ≤ G := (abs_nonneg _).trans hinv
  have hG₁ : 0 ≤ G₁ := (abs_nonneg _).trans (hsl 0)
  simp only [affineClock]
  refine ⟨?_,?_,?_⟩
  · rw [(hU 0).1,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hinv htU (norm_nonneg _) hG
  · rw [(hU 0).2.1]
    exact hbU
  · intro i
    rw [(hU i).2.2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact (add_le_add (hyU i) (mul_le_mul (hsl i) htU (norm_nonneg _) hG₁)).trans_eq (by ring)

theorem piola_first_jet_scale (q : Chart) (p : Point) (ε H C G G₁ : ℝ)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hG : 0 ≤ G) (hG₁ : 0 ≤ G₁)
    (hJ : 0 ≤ q.J p) (hJ₁ : q.J p ≤ 1)
    (hgeom : 1 + |D dt q.Φ p| + ∑ i : Axis, |q.K i p| ≤ H)
    (ht : ‖D dt q.U p‖ ≤ G*(C*ε))
    (hb : ‖D db q.U p‖ ≤ C*ε)
    (hy : ∀ i : Axis, ‖D (dy i) q.U p‖ ≤ (1+G₁)*(C*ε)) :
    q.J p * (‖D dt q.U p‖ + ∑ i : Axis, ‖D (dy i) q.U p‖) +
          (1 + |D dt q.Φ p| + ∑ i : Axis, |q.K i p|) * ‖D db q.U p‖ ≤
      (G+2*(1+G₁)+H)*C*ε := by
  have hH : 0 ≤ H := le_trans (by positivity) hgeom
  have hT : ‖D dt q.U p‖ + ∑ i : Axis, ‖D (dy i) q.U p‖ ≤
      (G+2*(1+G₁))*(C*ε) := by
    rw [Fin.sum_univ_two]
    exact (add_le_add ht (add_le_add (hy 0) (hy 1))).trans_eq (by ring)
  have hA : q.J p * (‖D dt q.U p‖ + ∑ i : Axis, ‖D (dy i) q.U p‖) ≤
      (G+2*(1+G₁))*(C*ε) :=
    (mul_le_mul_of_nonneg_left hT hJ).trans (mul_le_of_le_one_left (by positivity) hJ₁)
  exact (add_le_add hA (mul_le_mul hgeom hb (norm_nonneg _) hH)).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.native_first_jets_from_pulled
#print axioms MHDFourCusp.MHD.PressureWord.Top.piola_first_jet_scale

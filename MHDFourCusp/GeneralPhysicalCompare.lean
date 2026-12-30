import MHDFourCusp.GeneralPhysicalBall

/-!
# Pairwise localization and the possible first families in the presence of ties
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology MeasureTheory
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureEnergy (Point Space)
open MHDFourCusp.Cauchy (SurfaceData Height TorusPeriodic)
open PressureWord.Top.Joint.Fiber (PencilBounds coreWidth coreWidth_pos)
open CartesianEnergy.Sobolev (H embed representative lift surface)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {d : PlaneBounds} {d₀ : Family → Localization.Profile} {β ε ρ l : ℝ}
    {τ x : Family → ℝ} {T Y : SurfaceData} {R : Height} {i j : Family}
    {φ : ℝ → State} {C : Set (PencilBounds × IncomingBounds)} {m N P : ℕ}
    {prior : Family → Family → Prop}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100

open CartesianEnergy.Sobolev (normTen)

theorem Located.difference {f f' : Angles → ℝ} {a : ℝ}
    (sf : ContDiff ℝ 10 f) (sf' : ContDiff ℝ 10 f')
    (p : ∀ z, ∀ j : ℕ, j ≤ 10 → ‖iteratedFDeriv ℝ j (fun y => f y-a) z‖ ≤ ε^16)
    (q : ∀ z, ∀ j : ℕ, j ≤ 10 → ‖iteratedFDeriv ℝ j (fun y => f' y-a) z‖ ≤ ε^16) :
    normTen (fun y => f y-f' y) ≤ 11*(2*ε^16) := by
  let u := fun y => f y-a
  let w := fun y => f' y-a
  have eq : (fun y => f y-f' y) = u + -w := by
    funext y
    simp only [u,w,Pi.add_apply,Pi.neg_apply]
    ring
  rw [eq,normTen]
  calc
    _ ≤ ∑ _ ∈ Finset.range 11, 2*ε^16 := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ 10 := Finset.mem_range_succ_iff.mp hj
      have le : (j : WithTop ℕ∞) ≤ 10 := by exact_mod_cast hj'
      have su : ContDiff ℝ j u := (sf.sub contDiff_const).of_le le
      have sw : ContDiff ℝ j w := (sf'.sub contDiff_const).of_le le
      apply ciSup_le
      intro z
      rw [iteratedFDeriv_add_apply (f := u) (g := -w) su.contDiffAt sw.neg.contDiffAt,
        iteratedFDeriv_neg_apply, two_mul]
      exact (norm_add_le _ _).trans
        (add_le_add (p z j hj') ((norm_neg _).trans_le (q z j hj')))
    _ = _ := by simp

theorem Located.pair {a b : ℝ} {f g f' g' : Angles → ℝ}
    (h : Located ε a b f g) (k : Located ε a b f' g') :
    normTen (fun z => f z-f' z) + normTen (fun z => g z-g' z) ≤ 44*ε^16 ∧
    ∀ y z, |g y-g' z| ≤ 2*ε^16 := by
  have t := Located.difference h.smooth k.smooth (a := a) (ε := ε)
    (fun z j hj => (h.price z j hj).1) (fun z j hj => (k.price z j hj).1)
  have x := Located.difference h.position k.position (a := b) (ε := ε)
    (fun z j hj => (h.price z j hj).2) (fun z j hj => (k.price z j hj).2)
  refine ⟨(add_le_add t x).trans_eq (by ring),?_⟩
  intro y z
  rw [two_mul]
  exact (abs_sub_le _ b _).trans (add_le_add (h.close y).2
    ((abs_sub_comm _ _).trans_le (k.close z).2))

theorem IncomingSurface.first_window {A : ℝ} {b : PencilBounds} {c : IncomingBounds}
    {e : PressureRows.Eigen} (h : IncomingSurface m v i b c e β ε (τ i-ε^50) (T i) (Y i))
    (ht : A ≤ l+ε^50) {y : Angles} (eq : A = T i y) : τ i ≤ l + 3*ε^50/2 := by
  have times := h.2.2.2.2.1 y
  linarith only [ht,eq,times.1]

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Located.difference
#print axioms MHDFourCusp.MHD.General.Comparison.Located.pair
#print axioms MHDFourCusp.MHD.General.Comparison.IncomingSurface.first_window

import MHDFourCusp.FirstLimitAngles
import MHDFourCusp.FirstCoreWords
import MHDFourCusp.FirstUniform

/-!
# Fixed physical disks in the same incoming sequence

Keep a disk at an arbitrary depth below the first slice. All estimates
are uniform in that depth. Only the index from which they hold is allowed
to depend on the depth. The same construction with an earlier reference
time handles points of the open slab.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9900
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development Greatest)
open FullCover (Angles)
open FullAtlas (event event_coordinates)
open PressureRows (Chart label)
open CartesianEnergy (perturbedProblem Ball)
open CartesianEnergy.ReferenceComparison (uniform_restart)
open Cartesian (time spaceProj)
open Cauchy.FirstLimit (gap reach reach_pos ledge)
open Collar (fixedEigen)
open scoped ContDiff

theorem Budget.core_disks (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {c₀ : ℝ} (ball : Ball c₀) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {ξ : ℕ → PressureEnergy.Space → State}
        {d : ∀ j, Development (perturbedProblem ε (ξ j))}
        {t₀ x₀ t : ℝ} {T X : Angles → ℝ}
        {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point} {f : Filter ℕ},
      let R := coreWidth i k w.Δ*ε^6
      0 < t₀ → (∀ y, t ≤ T y) → (∀ y, |X y-x₀| ≤ R/4) →
      (∀ j, ∃ (q₀ : Chart) (l b : Strip.Point 2) (r κ c A : ℝ),
        0 < r ∧ l 0 = -r ∧ b 0 = r ∧
        (∀ z : Fin 2, l z.succ = 0) ∧ (∀ z : Fin 2, b z.succ = 2*Real.pi) ∧
        Source (d j) q₀ t₀ ε c k A l b ∧ q₀.e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc l b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) ∧
        Nonempty (CenteredPencil (d j) q₀ t₀ i ε κ w l b (S j) (Y j)) ∧
        (∀ y z, |label (Y j y)-label (Y j z)| ≤ ‖y-z‖) ∧
        (∀ y z, |S j y-S j z| ≤ ‖y-z‖)) →
      (∀ y, Tendsto (fun j => t₀+S j y) f (𝓝 (T y))) →
      (∀ y, Tendsto (fun j => label (Y j y)) f (𝓝 (X y))) →
      ∀ δ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ u ≤ t, ∀ a > (0:ℝ), ∀ p : Point,
        |Cartesian.longitudinal 2 p-x₀| < R/4 →
        δ ≤ gap T X u (Cartesian.longitudinal 2 p) (FullAtlas.transverse p) →
        ∀ᶠ j in f, ∀ z : Point, t₀ < time 2 z → time 2 z ≤ u-a →
          ‖spaceProj 2 z-spaceProj 2 p‖ ≤ reach R δ →
          z ∈ (d j).dom ∧ ContDiffAt ℝ ∞ (d j).sol z ∧
          ‖(d j).sol z-MHD.rest‖ ≤ (1+|M|)*ε ∧
          ∀ α : Word, α.length ≤ 12 → ‖jet α (d j).sol z‖ ≤ H := by
  filter_upwards [w.words_off_contact i hk M ball,self_mem_nhdsWithin] with
    ε words he ξ d t₀ x₀ t T X S Y f R start first close pencils times positions δ hδ
  change 0 < ε at he
  have hR : 0 < R := mul_pos (coreWidth_pos i hk w.hΔ) (pow_pos he 6)
  obtain ⟨H,hH,useWords⟩ := words (δ/2) (half_pos hδ)
  have prices (j) : (∀ y z, |label (Y j y)-label (Y j z)| ≤ ‖y-z‖) ∧
      ∀ y z, |t₀+S j y-(t₀+S j z)| ≤ ‖y-z‖ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pos,tm⟩ := pencils j
    exact ⟨pos,fun y z => by rw [add_sub_add_left_eq_sub]; exact tm y z⟩
  refine ⟨H,hH,?_⟩
  intro u hu a ha p core away
  have off := Cauchy.FirstLimit.off (A := fun j y => t₀+S j y) (Z := fun j y => label (Y j y))
    (fun y => hu.trans (first y)) (fun j => (prices j).2) (fun j => (prices j).1)
    times positions hR hδ ha (FullAtlas.transverse p) (close _) core away
  filter_upwards [off] with j regular z lower upper inside
  rw [← dist_eq_norm] at inside
  have dx : |Cartesian.longitudinal 2 z-Cartesian.longitudinal 2 p| ≤ reach R δ := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (spaceProj 2 z) (spaceProj 2 p) 0).trans inside
  have dy : ‖FullAtlas.transverse z-FullAtlas.transverse p‖ ≤ reach R δ := by
    rw [← dist_eq_norm]
    exact (dist_pi_le_iff (reach_pos hR hδ).le).mpr fun l =>
      (dist_le_pi_dist (spaceProj 2 z) (spaceProj 2 p) l.succ).trans inside
  obtain ⟨before,sep,near⟩ := regular (time 2 z) (Cartesian.longitudinal 2 z) (FullAtlas.transverse z)
    upper dx dy
  obtain ⟨q₀,l,b,r,κ,c,A,hr,left,right,lo,up,src,row,init,⟨h⟩,_⟩ := pencils j
  have bound := useWords h start hr left right lo up src row init (FullAtlas.transverse z)
    (time 2 z) (Cartesian.longitudinal 2 z) lower before sep near
  dsimp only at bound
  rw [event_coordinates] at bound
  exact ⟨bound.1,bound.2.1,bound.2.2.1.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (le_abs_self M) 1) he.le),bound.2.2.2⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.core_disks

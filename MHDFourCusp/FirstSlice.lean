import MHDFourCusp.FirstCore
import MHDFourCusp.FirstExterior
import MHDFourCusp.FirstExact

/-!
# The first complete slab and its exact last section

The same perturbation is used for the exterior horizontal comparison
and the centered pencil. At the scale ε⁶ the exterior cylinders overlap
the strip where the core inverse is valid. This avoids extending any
profile through its actual singularity.
-/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 10500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology Family
open FullBoundary (Development Greatest)
open FullCover (Angles)
open FullAtlas (event event_coordinates)
open PressureRows (Chart label)
open CartesianEnergy (perturbedProblem SmallData)
open CartesianEnergy.ReferenceComparison (horizontal_exterior)
open Cartesian (time)
open Cauchy (contacts Joined)
open Collar (fixedEigen)
open scoped ContDiff

theorem Budget.first_slice (w : Budget) {k r₀ : ℝ} (hk : 0 < k) (M : ℝ)
    {N : ℕ} (hN : 21 ≤ N) (hr₀ : 0 < r₀) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {D C T U τ a x}, Regional.Ready ε 1 D r₀ C T U τ a x →
      ∀ ξ : PressureEnergy.Space → State,
      (ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) → SmallData N P ε ξ →
      (∀ z, Divergence.datumDiv ξ z = 0) →
      ∀ {u : Development (perturbedProblem ε ξ)} {q₀ : Family → Chart}
        {l b : Strip.Point 2} {κ r c A : ℝ}
        {S : Family → Angles → ℝ} {Y : Family → Angles → Point},
      let s := fun i => τ i-ε^50
      Greatest u → (∀ i, 0 < s i) → FourGraphs u q₀ s ε κ S Y →
      CenteredPencil u (q₀ rightFast) (s rightFast) rightFast ε (ε*κ) w l b
        (S rightFast) (Y rightFast) →
      0 < r → l 0 = -r → b 0 = r →
      (∀ j : Fin 2, l j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u (q₀ rightFast) (s rightFast) ε c k A l b →
      (q₀ rightFast).e = (fixedEigen rightFast).scaled ε →
      (∀ y : Icc l b, dist ((q₀ rightFast).args (atLabel (s rightFast) y)) (MHD.rest,0) ≤ M*ε) →
      Continuous (absolutePosition Y rightFast) →
      (∀ y, |absolutePosition Y rightFast y-x rightFast| ≤ ε^24) →
      let times := absoluteTime s S
      let X := absolutePosition Y
      ∃ t > (0:ℝ), Joined.Minimum times t ∧
        (∀ i y, t = times i y → i = rightFast) ∧
        IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ p, 0 ≤ time 2 p → time 2 p < b → p ∈ u.dom} t ∧
        ∀ x y, (event t x y ∉ u.dom ↔ ∃ i, t = times i y ∧ x = X i y) ∧
          (event t x y ∉ u.dom ↔ t = times rightFast y ∧ x = X rightFast y) := by
  let W := coreWidth rightFast k w.Δ
  have hw : 0 < W := coreWidth_pos rightFast hk w.hΔ
  obtain ⟨P,hP,far⟩ := horizontal_exterior (m := 12) hN hr₀ (half_pos hw)
  have shift : ∀ᶠ e in 𝓝 (0:ℝ), e^18 < W/2 :=
    (show ContinuousAt (fun e : ℝ => e^18) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos hw)
  refine ⟨P,hP,?_⟩
  filter_upwards [far,w.through_core rightFast hk M,shift.filter_mono nhdsWithin_le_nhds]
    with ε ext core small D C T U τ a x g ξ smooth size div u q₀ l b κ r c A S Y s hu start
      graphs h hr left right lo up src row init posC place
  obtain ⟨δ,B,hδ,_,outside⟩ := ext
  obtain ⟨_,early,disk⟩ := outside g ξ smooth size div u hu
  have he := g.formation.endpoints.separation.positive
  have hh := pow_pos he 50
  apply graphs.first_of_inside (fun _ => rfl) start
  intro p hp first miss
  let i := rightFast
  let y := FullAtlas.transverse p
  rcases le_or_gt (time 2 p) (s i) with old|live
  · exact early p hp (old.trans_lt (lt_add_of_pos_right _ (half_pos hh)))
  rcases le_or_gt (W/2*ε^6) |Cartesian.longitudinal 2 p-x i| with away|near
  · obtain ⟨_,_,_,cut,graph⟩ := graphs.graphs i
    have gap : time 2 p - s i ≤ 3*ε^50 := by
      have e : time 2 p ≤ s i + S i y := first y
      linarith only [e,(graph.bounds y).2,cut,hh]
    exact (disk (Cartesian.spaceProj 2 p) away p live.le gap
      (by rw [sub_self,norm_zero]; exact hδ.le)).1
  have width : |Cartesian.longitudinal 2 p - label (Y i y)| < W*ε^6 := by
    have adjust : ε^24 < W/2*ε^6 := by
      simpa only [← pow_add] using mul_lt_mul_of_pos_right small (pow_pos he 6)
    have dist : |x i - label (Y i y)| ≤ ε^24 := by rw [abs_sub_comm]; exact place y
    apply (abs_sub_le _ (x i) _).trans_lt
    linarith only [near,dist,adjust]
  refine (core h hu (start i) hr left right lo up src row init (graphs.continuous_time i)
    posC p live first width ?_).1
  intro eq same
  apply miss
  refine ⟨i,y,?_⟩
  change p = event (s i+S i y) (label (Y i y)) y
  rw [← eq,← same]
  exact (event_coordinates p).symm

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.first_slice

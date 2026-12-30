import MHDFourCusp.TiltedCollarEntrance
import MHDFourCusp.TiltedCollarSideRay

/-!
# A single physical side-ray budget for all four selected branches

The amplitude threshold and the high-order bound are independent of
the chart, the label, the angular representative, the entrance time
and the choice of the magnetosonic family.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel)
open PressureRows (Chart D)

variable {q c : Chart} {y : Strip.Point 2} {N : ℕ} {A B ε t₀ κ H : ℝ}

theorem PositiveCylinder.mono_bound (tube : PositiveCylinder q y N A ε t₀)
    (he : 0 < ε) (hAB : A ≤ B) : PositiveCylinder q y N B ε t₀ := by
  intro t ht x hx
  obtain ⟨smooth,physical,jets⟩ := tube t ht x hx
  exact ⟨smooth,physical,fun β hp hn => (jets β hp hn).trans
    (div_le_div_of_nonneg_right hAB (by positivity))⟩

theorem SideRay.mono_bound (ray : SideRay q c y N ε t₀ A)
    (he : 0 < ε) (hAB : A ≤ B) : SideRay q c y N ε t₀ B := by
  refine ⟨ray.row,ray.physical,ray.start,ray.regular,?_⟩
  intro t ht β lo hi
  have hh := div_le_div_of_nonneg_right hAB (by positivity : 0 ≤ ε^(17*β.length+8))
  exact ⟨(ray.rough t ht β lo hi).1.trans hh,(ray.rough t ht β lo hi).2.trans hh⟩

/-- Useful also when a smaller spectral radius has been chosen to
meet a separate outgoing test. The row equality is the wall input. -/
theorem Spectrum.side_threshold (s : Spectrum κ H) (hA : 0 ≤ A) (hN : 4 ≤ N) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (i : Family) (q : Chart) (y : Strip.Point 2) (t₀ : ℝ),
        q.e = (fixedEigen i).scaled ε → Smooth q (atLabel t₀ y) →
        EntrySize q (atLabel t₀ y) A ε → PositiveCylinder q y (2*N) A ε t₀ →
        q.e.ℓ = Pressure.row (ε * Pressure.slope i) ∧
        dist (q.args (atLabel t₀ y)) (MHD.rest,0) ≤ κ/2 ∧
        (∀ j : Index, |D (Cartesian.e j) q.Φ (atLabel t₀ y)| ≤ entranceCost H A) ∧
        ∃ c : Chart, SideRay q c y N ε t₀ C ∧
          ∀ t ∈ spanTime t₀ ε, |c.Φ (atLabel t y)-q.Φ (atLabel t₀ y)| ≤ C*ε^41 := by
  let E := max A (entranceCost H A)
  have hE : 0 ≤ E := hA.trans (le_max_left _ _)
  have family (i : Family) := side_ray_threshold (fixedEigen i) s.contains
    (spectralBall_compact κ) (s.spec i) s.pos hE hN
  choose C hC prices using family
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  have bound (i : Family) : C i ≤ B := hB (Set.mem_range_self i)
  have small : ∀ᶠ ε : ℝ in 𝓝 0, A*ε < κ/2 :=
    (show ContinuousAt (fun x : ℝ => A*x) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos s.pos)
  refine ⟨B,(hC .rightFast).trans (bound _),?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr prices,
    eventually_nhdsWithin_of_eventually_nhds small] with ε he all hs
  change 0 < ε at he
  intro i q y t₀ row smooth size tube
  obtain ⟨room,first⟩ := s.entry he hs.le row smooth.valid size
  obtain ⟨c,ray,move⟩ := all i q y t₀ row smooth size.cap
    (fun j => (first j).trans (le_max_right _ _)) room
    (tube.mono_bound he (le_max_left _ _))
  refine ⟨by rw [row,fixed_row i he],room,first,c,ray.mono_bound he (bound i),?_⟩
  exact fun t ht => (move t ht).trans (mul_le_mul_of_nonneg_right (bound i) (by positivity))

/-- No spectral, speed, first derivative or post-entry chart hypothesis. -/
theorem fixed_side_threshold (hA : 0 ≤ A) (hN : 4 ≤ N) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (i : Family) (q : Chart) (y : Strip.Point 2) (t₀ : ℝ),
        q.e = (fixedEigen i).scaled ε → Smooth q (atLabel t₀ y) →
        EntrySize q (atLabel t₀ y) A ε → PositiveCylinder q y (2*N) A ε t₀ →
        ∃ c : Chart, SideRay q c y N ε t₀ C ∧
          ∀ t ∈ spanTime t₀ ε, |c.Φ (atLabel t y)-q.Φ (atLabel t₀ y)| ≤ C*ε^41 := by
  obtain ⟨κ,H,s⟩ := common_spectrum
  obtain ⟨C,hC,all⟩ := s.side_threshold hA hN
  refine ⟨C,hC,all.mono ?_⟩
  exact fun _ ray i q y t₀ row smooth size tube =>
    (ray i q y t₀ row smooth size tube).2.2.2

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Spectrum.side_threshold
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.fixed_side_threshold

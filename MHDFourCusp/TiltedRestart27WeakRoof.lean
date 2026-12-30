import MHDFourCusp.Timing
import MHDFourCusp.TiltedContactAdmissible
import MHDFourCusp.TiltedContactFace
import MHDFourCusp.TiltedRestart27ArrivalJets

/-!
# A common spacelike roof through the four actual limiting graphs

The lift uses one sixty-fourth of the physical width obtained by
normal inversion. Its time slope is paid directly by the limiting
angular bounds. No positive spacing at terminal time is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology Regional FullBoundary
open FullAtlas (event)
open FullCover (Angles)
open MHDFourCusp.Cauchy (Admissible contacts SurfaceData under face TorusPeriodic)
open MHDFourCusp.Cauchy.CuspRoof (roof lift times lift_price price_of_deriv peak_price)
open scoped ContDiff

theorem weak_lift {W : ℝ} (hW : 0 < W) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {S X : Angles → ℝ},
    ContDiff ℝ 10 S → ContDiff ℝ 10 X →
    (∀ z, 0 < S z ∧ S z ≤ 2*ε^50) →
    (∀ z, ‖fderiv ℝ S z‖ ≤ ε^16 ∧ ‖fderiv ℝ X z‖ ≤ ε^16) →
    ∀ p q, MHDFourCusp.Cauchy.top (MHDFourCusp.Cauchy.CuspRoof.lift (ε^50) (W*ε^6) S X) p -
      MHDFourCusp.Cauchy.top (MHDFourCusp.Cauchy.CuspRoof.lift (ε^50) (W*ε^6) S X) q ≤ 1/64*dist p q := by
  obtain ⟨L,hL,lip⟩ := peak_price
  have price : ∀ᶠ ε : ℝ in 𝓝 0, ε^16 + 3*ε^44*(L*((1+ε^16)/W)) < 1/64 :=
    (show ContinuousAt (fun e : ℝ => e^16+3*e^44*(L*((1+e^16)/W))) 0
      by fun_prop).eventually_lt continuousAt_const (by norm_num)
  filter_upwards [price.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε small hε
  change 0 < ε at hε
  intro S X sS sX pos deriv p q
  refine (lift_price (h := ε^50) (w := W*ε^6) (by positivity) (by positivity)
    hL lip (by positivity : 0 ≤ ε^16) (by positivity : 0 ≤ ε^16) pos
    (price_of_deriv sS fun y => (deriv y).1)
    (price_of_deriv sX fun y => (deriv y).2) p q).trans
    (mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) small.le) dist_nonneg)
  field_simp
  ring

theorem weak_roof (W : Family → ℝ) (hW : ∀ i, 0 < W i) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {P : Problem 2 State} {v : Development P} {D r : ℝ} {C τ a x : Family → ℝ}
      {T : ℝ → ℝ} {U : PlaneRays.Profile} {time place : SurfaceData},
    Ready ε 1 D r C T U τ a x → (∀ y, 2*ε^50 < T y) →
    lowerDomain T ε ⊆ v.dom →
    (∀ i y, |y-x i| ≤ (W i+1)*ε^6 → T y = τ i) →
    (∀ i, ContDiff ℝ 10 (time i) ∧ ContDiff ℝ 10 (place i) ∧
      TorusPeriodic (time i) ∧ (∀ j z, place i (Terminal.turn j z) = place i z) ∧
      ∀ z, ‖iteratedFDeriv ℝ 1 (fun y => time i y-τ i) z‖ ≤ ε^16 ∧
        ‖iteratedFDeriv ℝ 1 (fun y => place i y-x i) z‖ ≤ ε^16) →
    (∀ i z, time i z ∈ Icc (τ i-ε^50+ε^50/2) (τ i-ε^50+2*ε^50) ∧
      |place i z-x i| ≤ ε^24 ∧
      event (time i z) (place i z) z ∈ frontier v.dom ∧
      event (time i z) (place i z) z ∉ v.dom ∧
      ∀ y, |y-place i z| ≤ W i*ε^6 → ∀ t ∈ Ico 0 (time i z), event t y z ∈ v.dom) →
    let span := fun i z => time i z-(τ i-ε^50)
    let w := fun i => W i*ε^6
    let R := MHDFourCusp.Cauchy.CuspRoof.roof T (ε^50) w span place
    Admissible R ∧ ContDiff ℝ 10 (fun z : ℝ × Angles => R z.1 z.2) ∧
      MHDFourCusp.Cauchy.under R ⊆ v.dom ∧ MHDFourCusp.Cauchy.face R ∩ frontier v.dom = contacts time place ∧
      MHDFourCusp.Cauchy.face R \ v.dom = contacts time place ∧ (∀ i z, R (place i z) z = time i z) := by
  filter_upwards [eventually_all.mpr (fun i => weak_lift (hW i)),
    Ioo_mem_nhdsGT zero_lt_one] with ε small he
  intro P v D r C τ a x T U time place h floor old flat reg data span w R
  have hε : 0 < ε := he.1
  have hh := pow_pos hε 50
  have wide (i) : 0 < w i := mul_pos (hW i) (pow_pos hε 6)
  have clock (i z) : 0 < span i z ∧ span i z ≤ 2*ε^50 := by
    dsimp only [span]
    constructor <;> linarith only [hh,(data i z).1.1,(data i z).1.2]
  have sm (i) : ContDiff ℝ 10 (span i) := (reg i).1.sub contDiff_const
  have periodic (i j z) : span i (Terminal.turn j z) = span i z := by
    have eq : (Pi.single j (2*Real.pi) : Angles) =
        (2*Real.pi) • (Pi.single j 1 : Angles) := by
      funext k
      by_cases h : k = j <;> simp [Pi.single_apply,h]
    have per := (reg i).2.2.1 j z
    rw [eq] at per
    exact congrArg (fun b => b-(τ i-ε^50)) per
  have slope (i) := small i (sm i) (reg i).2.1 (clock i) (by
    intro z
    have fee (f : Angles → ℝ) (b : ℝ) :
        ‖iteratedFDeriv ℝ 1 (fun y => f y-b) z‖ = ‖fderiv ℝ f z‖ := by
      rw [show 1 = 0+1 by rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero,
        fderiv_sub_const]
    have pair := (reg i).2.2.2.2 z
    rw [fee,fee] at pair
    dsimp only [span]
    rw [fderiv_sub_const]
    exact pair)
  have base : ContDiff ℝ 10 T := h.tops.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨MHDFourCusp.Cauchy.CuspRoof.admissible hh floor h.tops.slope
    (fun i z => (clock i z).1) periodic (fun i => (reg i).2.2.2.1) slope,
    MHDFourCusp.Cauchy.CuspRoof.smooth base sm (fun i => (reg i).2.1),?_⟩
  have exact_times : times τ (ε^50) span = time :=
    by funext i z; dsimp only [times,span]; ring
  rw [← exact_times]
  apply MHDFourCusp.Cauchy.CuspRoof.exact_face hh floor (fun i z => (clock i z).1) wide _
    h.formation.endpoints.separation.time.injective
  · intro y z t ht lt
    apply old
    change 0 ≤ Cartesian.time 2 (event t y z) ∧ Cartesian.time 2 (event t y z) <
      T (Cartesian.longitudinal 2 (event t y z))-ε^50/2
    simpa only [FullAtlas.time_event,FullAtlas.long_event] using And.intro ht lt
  · rw [exact_times]
    exact fun i y z hy => (data i z).2.2.2.2 y hy.le
  · rw [exact_times]
    rintro _ ⟨i,z,rfl⟩
    exact ⟨(data i z).2.2.1,(data i z).2.2.2.1⟩
  · intro i y z hy
    apply flat
    apply (abs_sub_le y (place i z) (x i)).trans
    rw [add_mul,one_mul]
    exact add_le_add hy.le ((data i z).2.1.trans
      (pow_le_pow_of_le_one he.1.le he.2.le (by decide)))

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.weak_lift
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.weak_roof

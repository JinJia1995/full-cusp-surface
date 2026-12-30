import MHDFourCusp.GeneralProfile
import MHDFourCusp.TiltedRestart27Flux
import MHDFourCusp.RegularDevelopment

/-!
# Initial norm and the physical Friedrichs solve at an arbitrary background

Use the actual plane trace as the reference in the spatial norm. This
makes the difference exactly the three-dimensional perturbation even
when the longitudinal magnetic field differs from the example. The
perturbation need not be compactly supported.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp Cusp.FullBoundary Set Filter Topology MeasureTheory
open Cauchy.Native (ax)
open PressureEnergy (Space)
open CartesianEnergy (SmallData frozen)
open scoped ContDiff

variable {b ε C r : ℝ} {φ : ℝ → State} {N P : ℕ} {ξ : Space → State}

theorem support_radius (h : PlaneProfile φ) :
    ∃ D > (0:ℝ), ∀ x, D < |x| → φ x = 0 := by
  obtain ⟨D,hD⟩ := h.2.1.isCompact.exists_bound_of_continuousOn
    (f := id) continuousOn_id
  refine ⟨|D|+1,by positivity,?_⟩
  intro x hx
  apply image_eq_zero_of_nmem_tsupport
  intro he
  have hs := hD x he
  rw [id_eq,Real.norm_eq_abs] at hs
  linarith only [hx,hs,le_abs_self D]

theorem data_flat (h : PlaneProfile φ) (b ε : ℝ) :
    ∃ R : ℝ, ∀ x y : ℝ, (R ≤ x ∧ R ≤ y) ∨ (x ≤ -R ∧ y ≤ -R) →
      data b φ ε x = data b φ ε y := by
  obtain ⟨D,_,hd⟩ := support_radius h
  refine ⟨D+1,?_⟩
  intro x y hxy
  have hx : D < |x| := by rcases hxy with h|h <;>
    linarith only [h.1,le_abs_self x,neg_le_abs x]
  have hy : D < |y| := by rcases hxy with h|h <;>
    linarith only [h.2,le_abs_self y,neg_le_abs y]
  rw [data,data,hd x hx,hd y hy]

theorem datum_smooth (h : PlaneProfile φ) (b ε : ℝ) (hξ : ContDiff ℝ ∞ ξ) :
    ContDiff ℝ ∞ (datum b φ ε ξ) :=
  ((data_smooth h b ε).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff).add hξ

theorem datum_periodic (h : GraphStep.Periods ξ) (b : ℝ) (φ : ℝ → State) (ε : ℝ) :
    GraphStep.Periods (datum b φ ε ξ) := by
  intro i z
  rw [datum,datum,h i z]
  simp [Pi.single_apply]

/-- The Sobolev constant is independent of the profile, its support,
the background, the exponent and the chosen number of derivatives. -/
theorem perturbation_bound (hN : 3 ≤ N) (he : 0 < ε) (hs : SmallData N P ε ξ)
    (hξ : ContDiff ℝ ∞ ξ) (hp : GraphStep.Periods ξ) (x : Space) :
    ‖ξ x‖ ≤ 8 * ε^P := by
  let R := fun _ : ℝ => (0:ℝ)
  have hR : ContDiff ℝ ∞ R := contDiff_const
  have hv : ContDiff ℝ ∞ (frozen ξ) := hξ.comp (Cartesian.spaceProj 2).contDiff
  have ht := CartesianEnergy.frozen_periodic hp
  have hx : CartesianEnergy.initial (frozen ξ) = ξ :=
    funext (CartesianEnergy.frozen_initial _)
  have hd := CartesianEnergy.initial_density hR ht (fun _ _ => hv.contDiffAt) N
  rw [hx] at hd
  have hi := hs.1
  rw [← hd] at hi
  have hu := CartesianEnergy.initial_sup hR ht (fun _ _ => hv.contDiffAt) hi
    (show 0+3 ≤ N from hN) (fun _ => 0) x
  rw [CartesianEnergy.spaceJet_zero,CartesianEnergy.push_event,zero_mul,
    CartesianEnergy.frozen_initial,CartesianEnergy.energy,hd] at hu
  apply le_of_sq_le_sq _ (by positivity)
  refine hu.trans ((mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0:ℝ) ≤ 64)).trans ?_)
  rw [Nat.mul_comm 2 P,pow_mul]
  exact le_of_eq (by ring)

theorem datum_bound (hb : ∀ x, ‖φ x‖ ≤ C) (b : ℝ) (hN : 3 ≤ N) (hP : 1 ≤ P)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hs : SmallData N P ε ξ) (hξ : ContDiff ℝ ∞ ξ)
    (hp : GraphStep.Periods ξ) (x : Space) :
    dist (datum b φ ε ξ x) (background b) ≤ ε*(C+8) := by
  have hs' := perturbation_bound hN he hs hξ hp x
  have hpow : ε^P ≤ ε := pow_le_of_le_one he.le he₁ (by omega)
  rw [dist_eq_norm,datum,data,add_assoc,add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
  linarith only [hs',hpow,mul_le_mul_of_nonneg_left (hb (x 0)) he.le]

theorem perturbation_six (hN : 6 ≤ N) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hs : SmallData N P ε ξ) (hξ : ContDiff ℝ ∞ ξ) : GraphStep.Six ξ 1 := by
  intro α ha
  obtain ⟨hi,hb⟩ := CartesianEnergy.Solenoidal.word_mass hξ hs.1 (ha.trans hN)
  exact ⟨hi,hb.trans (hs.2.trans (pow_le_one₀ he.le he₁))⟩

def cauchyDatum (b : ℝ) (φ : ℝ → State) (ε : ℝ) (ξ : Space → State) :=
  CartesianEnergy.asDatum (datum b φ ε ξ)

theorem lift_eq (b : ℝ) (φ : ℝ → State) (ε : ℝ) (ξ : Space → State) :
    Cauchy.lift (cauchyDatum b φ ε ξ) = Cartesian.lift (datum b φ ε ξ) := by
  funext z
  exact congrFun (CartesianEnergy.unwrap _) (Cartesian.spaceProj 2 z)

theorem native_periodic (b : ℝ) (φ : ℝ → State) (ε : ℝ) (hp : GraphStep.Periods ξ) :
    ∀ i, Function.Periodic (Cartesian.lift (datum b φ ε ξ)) (ax.period i) := by
  intro i
  have h := Cartesian.lift_period (datum_periodic hp b φ ε i)
  rw [map_smul,Cartesian.spatial_single] at h
  rw [Cauchy.Native.ax,Cartesian.axes_period]
  exact h

private theorem native_difference (h : PlaneProfile φ) (b ε : ℝ)
    (hξ : ContDiff ℝ ∞ ξ) (N : ℕ) :
    Cusp.Entry.spatialDensity Cartesian.e none N (Cartesian.lift (datum b φ ε ξ))
        (data b φ ε ∘ Cartesian.longitudinal 2) =
      Cusp.Entry.spatialDensity Cartesian.e none N (Cartesian.lift ξ) (fun _ => 0) := by
  have hg := Cartesian.lift_smooth (datum_smooth h b ε hξ)
  have hf := (data_smooth h b ε).comp (Cartesian.longitudinal 2).contDiff
  have he : Cartesian.lift (datum b φ ε ξ) - (data b φ ε ∘ Cartesian.longitudinal 2) =
      Cartesian.lift ξ - (fun _ => 0) := by
    funext z
    change data b φ ε (z (some 0)) + ξ (Cartesian.spaceProj 2 z) -
      data b φ ε (z (some 0)) = ξ (Cartesian.spaceProj 2 z) - 0
    rw [add_sub_cancel_left,sub_zero]
  funext z
  unfold Cusp.Entry.spatialDensity
  apply Finset.sum_congr rfl
  intro α _
  have hw := congrArg (Chain.mixed Cartesian.e α) he
  rw [Chain.mixed_sub _ _ hg hf,Chain.mixed_sub _ _ (Cartesian.lift_smooth hξ)
    contDiff_const] at hw
  exact congrArg (fun w => ‖w‖^2) (congrFun hw z)

theorem native_slice {K : Set State} (h : PlaneProfile φ)
    (hξ : ContDiff ℝ ∞ ξ) (hs : GraphStep.Six ξ 1)
    (hv : ∀ x, datum b φ ε ξ x ∈ K) :
    StripNorm.SliceBound ax Cauchy.Native.volume (data b φ ε ∘ Cartesian.longitudinal 2)
      K (Cartesian.lift (datum b φ ε ξ)) 0 (GraphStep.budget 1) := by
  have hh : GraphStep.Six (ξ - fun _ => (0:State)) 1 := by
    rw [show (fun _ : Space => (0:State)) = 0 from rfl,sub_zero]
    exact hs
  have hm := GraphStep.slice_of_six (H := Set.univ) hξ (fun _ => mem_univ _) hh
  refine ⟨fun _ => hv _,?_⟩
  simp_rw [native_difference h b ε hξ]
  exact hm.2

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.perturbation_bound
#print axioms MHDFourCusp.MHD.General.datum_bound
#print axioms MHDFourCusp.MHD.General.native_slice

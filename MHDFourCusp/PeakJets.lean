import MHDFourCusp.PeakSmall

/-!
# All profile jets depend continuously on the small parameter
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {U V : ℝ → ℝ}

theorem path_jets (hu : Local U) (hv : Local V) {I : Type*} [TopologicalSpace I]
    {t : I → ℝ} (ht : Continuous t) (n : ℕ) :
    Continuous (jet (fun s => (path_local hu hv (t s)).plane) n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : I × ℝ => iteratedDeriv n (data (path U V (t z.1))) z.2
  have e (s x : ℝ) : iteratedDeriv n (data (path U V s)) x =
      iteratedDeriv n ψ x • Prescribed.acoustic 1 0 +
      (s*iteratedDeriv n U x+s^2*iteratedDeriv n V x) • Prescribed.acoustic 0 1 := by
    rw [data,Prescribed.pair_iterated Bump.smooth (path_local hu hv s).smooth,
      Prescribed.pair,Prescribed.acoustic_split,path_iterated hu hv]
  simp_rw [e]
  have P := (contDiff_infty.mp Bump.smooth n).continuous_iteratedDeriv n le_rfl
  have F := (contDiff_infty.mp hu.smooth n).continuous_iteratedDeriv n le_rfl
  have G := (contDiff_infty.mp hv.smooth n).continuous_iteratedDeriv n le_rfl
  exact ((P.comp continuous_snd).smul continuous_const).add
    ((((ht.comp continuous_fst).mul (F.comp continuous_snd)).add
      (((ht.comp continuous_fst).pow 2).mul (G.comp continuous_snd))).smul continuous_const)

theorem pair_small {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ V, ContDiff ℝ ∞ V → Small 3 δ V →
      Prescribed.NearThree η (pulse ψ) (data V) := by
  obtain ⟨d,hd,g⟩ := Prescribed.pair_control hη
  refine ⟨d,hd,?_⟩
  intro V hv h n hn x
  rw [data,pulse,Prescribed.pair_iterated Bump.smooth hv,
    Prescribed.pair_iterated (V := 0) Bump.smooth contDiff_const]
  apply g
  · simpa using hd
  · have e : iteratedDeriv n (0 : ℝ → ℝ) = 0 := by
      induction n with
      | zero => rw [iteratedDeriv_zero]
      | succ n ih => rw [iteratedDeriv_succ,ih (by omega)]; simp
    rw [e,Pi.zero_apply,dist_zero_right,Real.norm_eq_abs]
    exact h n hn x

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.path_jets
#print axioms MHDFourCusp.MHD.General.OnePeak.pair_small

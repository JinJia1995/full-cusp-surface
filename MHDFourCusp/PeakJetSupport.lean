import MHDFourCusp.PeakCompact

/-!
# The fixed support controls all derivatives of the velocity
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] {V : I → ℝ → ℝ} {D δ : ℝ}

theorem SmoothFamily.compact (h : SmoothFamily V D) (s : I) : HasCompactSupport (V s) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -D) (b := D))
  intro x hx
  exact abs_le.mp (le_of_not_gt (fun g => hx (h.outer s x g)))

theorem SmoothFamily.support (h : SmoothFamily V D) (s : I) (x : ℝ) (hx : max 1 D < |x|) :
    data (V s) x = 0 := by
  obtain ⟨a,b⟩ := max_lt_iff.mp hx
  rw [data,Prescribed.pair,Bump.outside a.le,h.outer s x b,Prescribed.acoustic_zero]

theorem SmoothFamily.pullback (h : SmoothFamily V D) {J : Type*} [TopologicalSpace J]
    {f : J → I} (hf : Continuous f) : SmoothFamily (fun s => V (f s)) D :=
  ⟨fun s => h.smooth (f s),fun s => h.outer (f s),fun n =>
    (h.jets n).comp ((hf.comp continuous_fst).prodMk continuous_snd)⟩

theorem SmoothFamily.pair_jets (h : SmoothFamily V D)
    (hp : ∀ s, PlaneProfile (data (V s))) (n : ℕ) :
    Continuous (jet hp n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : I × ℝ => iteratedDeriv n (data (V z.1)) z.2
  have e (s x) : iteratedDeriv n (data (V s)) x =
      iteratedDeriv n ψ x • Prescribed.acoustic 1 0 +
      iteratedDeriv n (V s) x • Prescribed.acoustic 0 1 := by
    rw [data,Prescribed.pair_iterated Bump.smooth (h.smooth s),
      Prescribed.pair,Prescribed.acoustic_split]
  simp_rw [e]
  have P := (contDiff_infty.mp Bump.smooth n).continuous_iteratedDeriv n le_rfl
  exact ((P.comp continuous_snd).smul continuous_const).add
    ((h.jets n).smul continuous_const)

theorem SmoothFamily.jet_off (h : SmoothFamily V D) (s : I) (n : ℕ)
    (x : ℝ) (hx : D < |x|) : iteratedDeriv n (V s) x = 0 := by
  induction n generalizing x with
  | zero => rw [iteratedDeriv_zero,h.outer s x hx]
  | succ n ih =>
    have e : iteratedDeriv n (V s) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [continuousAt_const.eventually_lt continuousAt_id.abs hx] with y hy
      exact ih y hy
    rw [iteratedDeriv_succ,e.deriv_eq,deriv_const]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.compact
#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.support
#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.pullback
#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.pair_jets
#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.jet_off

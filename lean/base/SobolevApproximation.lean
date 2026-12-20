import SobolevData
import SupportSqueeze
import AxialLimit
import LiftedJet

/-!
# Approximation with a fixed support interval

For a positive half-width D₀ the kernel has outer radius ρ and we
evaluate the convolution at P + (1 + ρ / D₀)(x₀ - P). A longitudinal
derivative contributes exactly one factor of 1 + ρ / D₀. All the
orders use the same sequence. If D₀ is nonpositive the perturbation
vanishes almost everywhere and every convolution is identically zero.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Set Strip
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {N : ℕ} {period : Fin n → ℝ} {P D₀ : ℝ}
  {J J' : List (Fin (n+1)) → Point n → E}

def supportWidth (D₀ : ℝ) : ℝ := if 0 < D₀ then D₀ else 1

theorem supportWidth_pos (D₀ : ℝ) : 0 < supportWidth D₀ := by
  unfold supportWidth
  split <;> positivity

def regularize (P D₀ : ℝ) (i : ℕ) (g : Point n → E) : Point n → E :=
  let h := supportWidth_pos D₀
  mollify h i g ∘ axial P (scale n h i)

omit [FiniteDimensional ℝ E] in
theorem WeakPerturbation.smooth (data : WeakPerturbation N period P D₀ J) (i : ℕ) :
    ContDiff ℝ ∞ (regularize P D₀ i (J [])) :=
  (mollify_smooth _ i (data.local_integrable [] (Nat.zero_le _))).comp
    (axial_smooth n P _)

omit [FiniteDimensional ℝ E] in
theorem WeakPerturbation.support (data : WeakPerturbation N period P D₀ J)
    (i : ℕ) (x : Point n) (far : D₀ ≤ |x 0-P|) : regularize P D₀ i (J []) x = 0 := by
  by_cases hD : 0 < D₀
  · have eq : supportWidth D₀ = D₀ := if_pos hD
    have same (r : ℝ) (hr : 0 < r) (e : r = D₀) :
        mollify hr i (J []) (axial P (scale n hr i) x) = 0 := by
      subst r
      exact squeeze_support hD i data.outside x far
    exact same _ (supportWidth_pos D₀) eq
  · let h := supportWidth_pos D₀
    let z := axial P (scale n h i) x
    apply integral_eq_zero_of_ae
    filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume z).ae
      data.outside] with y hy
    change D₀ ≤ |(z-y) 0-P| → J [] (z-y) = 0 at hy
    change kernel h i y • J [] (z-y) = 0
    rw [hy ((le_of_not_gt hD).trans (abs_nonneg _)),smul_zero]

omit [FiniteDimensional ℝ E] in
theorem WeakPerturbation.regular_period (data : WeakPerturbation N period P D₀ J)
    (i : ℕ) (j : Fin n) : Function.Periodic (regularize P D₀ i (J []))
      (period j • (Pi.single j.succ 1 : Point n)) := by
  apply axial_period
  · simp [Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero j))]
  exact mollify_period _ i (data.periodic j)

omit [FiniteDimensional ℝ E] in
theorem WeakPerturbation.mixed (data : WeakPerturbation N period P D₀ J)
    (i : ℕ) (α : List (Fin (n+1))) (hα : α.length ≤ N+1) (x : Point n) :
    let h := supportWidth_pos D₀
    Chain.mixed (fun j : Fin (n+1) => (Pi.single j 1 : Point n)) α
      (regularize P D₀ i (J [])) x =
      (scale n h i ^ α.count 0) • mollify h i (J α) (axial P (scale n h i) x) := by
  intro h
  unfold regularize
  rw [mixed_axial P _ (mollify_smooth h i (data.local_integrable [] (Nat.zero_le _))),
      data.mixed_mollify h i α hα]

theorem WeakPerturbation.jet_limit (data : WeakPerturbation N period P D₀ J)
    (a b : Point n) (base : Space n → E) (hb : ContDiff ℝ ∞ base)
    (α : List (Fin (n+1))) (hα : α.length ≤ N+1) :
    Tendsto (fun i =>
      Reg.smoothJet e a b (SimpleWave.Axes.origin e none) (spatial n) 0
        (base + lift (regularize P D₀ i (J []))) (hb.add (lift_smooth (data.smooth i)))
        (α.map some)) atTop
      (𝓝 (Reg.smoothJet e a b (SimpleWave.Axes.origin e none) (spatial n) 0 base hb (α.map some)
        + cellRow a b (J α) (data.square α hα _ isCompact_Icc))) := by
  let h := supportWidth_pos D₀
  let c := scale n h
  have lim : Tendsto c atTop (𝓝 1) := scale_tendsto n h
  let u := fun i => mollify h i (J α)
  have cont (i : ℕ) : Continuous (u i) :=
    (mollify_smooth h i (data.local_integrable α hα)).continuous
  let v := fun i => u i ∘ axial P (c i)
  have hv (i : ℕ) : MemLp (v i) 2 (volume.restrict (Icc a b)) :=
    continuous_square isCompact_Icc ((cont i).comp (axial_smooth n P (c i)).continuous)
  exact lifted_jet_tendsto a b base hb (fun i => regularize P D₀ i (J [])) data.smooth
    (fun i => hb.add (lift_smooth (data.smooth i))) α (fun i => c i ^ α.count 0)
    (by simpa only [one_pow] using lim.pow (α.count 0)) v hv (fun i => data.mixed i α hα)
    (J α) (data.square α hα _ isCompact_Icc)
    (axial_limit P c (scale_ge n h) lim u cont (J α) (data.square α hα)
      (mollify_local h (J α) (data.square α hα)) (Icc a b) isCompact_Icc)

end
end Cusp.Cartesian

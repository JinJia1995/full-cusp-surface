import MHDFourCusp.TiltedRestart27Limit
import MHDFourCusp.TiltedChartJetBound
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Limits with prescribed finite regularity on pressure and physical boxes

All derivative words use the common limit filter. For regularity
through order n one extra word is required. The estimates allow
arbitrary behavior away from the convex patch and prior to its
appearance in the approximating domains.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8100
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology
open PressureWord (Index Point jet step jet_smooth jet_cons step_smooth)
open PressureWord.Top.Joint.Fiber (iterated_norm_of_cartesian_words)
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set Point} {C : ℝ} {n : ℕ} {f : ℕ → Point → E}

theorem all_axes {D : Point → Point →L[ℝ] E}
    (h : ∀ j : Index, ContDiffOn ℝ n (fun x => D x (Cartesian.e j)) s) :
    ContDiffOn ℝ n D s := by
  rw [contDiffOn_clm_apply]
  intro u
  have basis : (∑ j : Index, u j • Cartesian.e j) = u := by
    funext j
    simp [Cartesian.e,Finset.sum_apply,Pi.single_apply,eq_comm]
  rw [← basis]
  simp only [map_sum,map_smul]
  exact ContDiffOn.sum fun j _ => contDiffOn_const.smul (h j)

theorem one_bound {g : Point → E} {x : Point}
    (hc : 0 ≤ C) (hg : ContDiffAt ℝ ∞ g x)
    (hb : ∀ α : PressureWord.Word, α.length = 1 → ‖jet α g x‖ ≤ C) :
    ‖fderiv ℝ g x‖ ≤ 4*C := by
  have h := iterated_norm_of_cartesian_words hc hg 1 hb
  rw [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero,pow_one] at h
  exact h

theorem two_bound {g : Point → E} {x : Point}
    (hc : 0 ≤ C) (hg : ContDiffAt ℝ ∞ g x)
    (hb : ∀ α : PressureWord.Word, α.length = 2 → ‖jet α g x‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ 16*C := by
  have h := iterated_norm_of_cartesian_words hc hg 2 hb
  rw [← norm_iteratedFDeriv_fderiv (n := 1),← norm_iteratedFDeriv_fderiv (n := 0),
    norm_iteratedFDeriv_zero] at h
  linarith

variable [FiniteDimensional ℝ E]

theorem words_continuous (hc : 0 ≤ C) (hs : Convex ℝ s)
    (h : ∀ᶠ i in along, ∀ x ∈ s, ContDiffAt ℝ ∞ (f i) x ∧
      ∀ α : PressureWord.Word, α.length ≤ 1 → ‖jet α (f i) x‖ ≤ C) :
    ContinuousOn (value f) s ∧
    ∀ x ∈ s, Tendsto (fun i => f i x) along (𝓝 (value f x)) := by
  have lim (x) (hx : x ∈ s) : Tendsto (fun i => f i x) along (𝓝 (value f x)) :=
    bounded (C := C) _ _ (h.mono (fun i hi => (hi x hx).2 [] (by simp)))
  refine ⟨(lipschitz (C := 4*C) f lim ?_).1,lim⟩
  filter_upwards [h] with i hi x hx y hy
  exact hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hi z hz).1.differentiableAt (by simp))
    (fun z hz => one_bound hc (hi z hz).1 (fun α hα => (hi z hz).2 α hα.le)) hx hy

theorem words_derivative (hc : 0 ≤ C) (hs : Convex ℝ s)
    (h : ∀ᶠ i in along, ∀ x ∈ s, ContDiffAt ℝ ∞ (f i) x ∧
      ∀ α : PressureWord.Word, α.length ≤ 2 → ‖jet α (f i) x‖ ≤ C) :
    let D := value (fun i => fderiv ℝ (f i))
    ∀ x ∈ s, HasFDerivWithinAt (value f) (D x) s x ∧
      ∀ j : Index, D x (Cartesian.e j) = value (fun i => step j (f i)) x := by
  intro D
  have hp : 0 ≤ 16*C := by positivity
  have hd : ∀ᶠ i in along, ∀ x ∈ s, HasFDerivWithinAt (f i) (fderiv ℝ (f i) x) s x :=
    h.mono fun _ hi x hx => ((hi x hx).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hb : ∀ᶠ i in along, ∀ x ∈ s, ‖f i x‖ ≤ 16*C ∧ ‖fderiv ℝ (f i) x‖ ≤ 16*C := by
    filter_upwards [h] with i hi x hx
    have h₀ : ‖f i x‖ ≤ C := (hi x hx).2 [] (by simp)
    have h₁ := one_bound hc (hi x hx).1 (fun α hα => (hi x hx).2 α (by omega))
    exact ⟨by linarith,by linarith⟩
  have hl : ∀ᶠ i in along, ∀ x ∈ s, ∀ y ∈ s,
      ‖fderiv ℝ (f i) y - fderiv ℝ (f i) x‖ ≤ 16*C*‖y-x‖ := by
    filter_upwards [h] with i hi x hx y hy
    exact hs.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hi z hz).1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (fun z hz => two_bound hc (hi z hz).1 (fun α hα => (hi z hz).2 α hα.le)) hx hy
  intro x hx
  obtain ⟨der,_,lim⟩ := (first f (fun i => fderiv ℝ (f i)) hp hs hd hb hl).2 x hx
  exact ⟨der,fun j => (((ContinuousLinearMap.apply ℝ E (Cartesian.e j)).continuous.tendsto _).comp lim).limUnder_eq.symm⟩

theorem words_regular (hc : 0 ≤ C) (hs : Convex ℝ s)
    (h : ∀ᶠ i in along, ∀ x ∈ s, ContDiffAt ℝ ∞ (f i) x ∧
      ∀ α : PressureWord.Word, α.length ≤ n+1 → ‖jet α (f i) x‖ ≤ C) :
    ContDiffOn ℝ n (value f) s ∧
    ∀ x ∈ interior s, ∀ α : PressureWord.Word, α.length ≤ n →
      Tendsto (fun i => jet α (f i) x) along (𝓝 (jet α (value f) x)) := by
  induction n generalizing f with
  | zero =>
    have c := words_continuous hc hs h
    refine ⟨by simpa using c.1,?_⟩
    intro x hx α hα
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hα)
    subst α
    exact c.2 x (interior_subset hx)
  | succ n ih =>
    let D := value (fun i => fderiv ℝ (f i))
    have h₂ := words_derivative (f := f) hc hs
      (h.mono fun i hi x hx => ⟨(hi x hx).1,fun α hα => (hi x hx).2 α (by omega)⟩)
    have next (j : Index) := ih (f := fun i => step j (f i))
      (h.mono fun i hi x hx => ⟨step_smooth (hi x hx).1 j,fun α hα => by
        rw [← jet_cons]
        exact (hi x hx).2 _ (by simp; omega)⟩)
    have reg : ContDiffOn ℝ n D s := all_axes fun j =>
      (next j).1.congr fun x hx => (h₂ x hx).2 j
    refine ⟨?_,?_⟩
    · rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
      intro x hx
      rw [insert_eq_of_mem hx]
      exact ⟨s,self_mem_nhdsWithin,by simp,D,fun y hy => (h₂ y hy).1,reg⟩
    · intro x hx α hα
      cases α with
      | nil =>
        exact bounded (C := C) f x
          (h.mono fun _ hi => (hi x (interior_subset hx)).2 [] (by simp))
      | cons j α =>
        have germ : step j (value f) =ᶠ[𝓝 x] value (fun i => step j (f i)) := by
          filter_upwards [isOpen_interior.mem_nhds hx] with y hy
          have m := h₂ y (interior_subset hy)
          exact (DFunLike.congr_fun (m.1.hasFDerivAt (mem_interior_iff_mem_nhds.mp hy)).fderiv
            (Cartesian.e j)).trans (m.2 j)
        simp only [jet_cons,(PressureWord.jet_congr germ α).eq_of_nhds]
        exact (next j).2 x hx α (by simp at hα; omega)

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.words_regular

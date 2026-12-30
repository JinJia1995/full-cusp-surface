import MHDFourCusp.GraphSlice
import MHDFourCusp.GeneralBackground

/-!
# Graph energy relative to a non-unit longitudinal field

Only the difference energy is translated to the fixed reference.
The physical graph profile used in the equation and in the range
test stays unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp Cusp.Cartesian Cusp.StripNorm Set
open Cauchy.Native (ax)
open scoped ContDiff

variable {g : ℝ → State} {M : ℝ}

theorem shift_density (hg : ContDiff ℝ ∞ g) (w : State) (N : ℕ) :
    Cusp.Entry.spatialDensity e none N (g ∘ Cartesian.longitudinal 2) (fun _ => w) =
      Cusp.Entry.spatialDensity e none N
        ((g - fun _ => w-rest) ∘ Cartesian.longitudinal 2) (fun _ => rest) := by
  have he : (g ∘ Cartesian.longitudinal 2) - (fun _ => w) =
      ((g - fun _ => w-rest) ∘ Cartesian.longitudinal 2) - (fun _ => rest) := by
    funext z
    simp only [Function.comp_apply,Pi.sub_apply]
    abel
  funext z
  unfold Cusp.Entry.spatialDensity
  apply Finset.sum_congr rfl
  intro α _
  have hs : ContDiff ℝ ∞ (g - fun _ => w-rest) := hg.sub contDiff_const
  have hw := congrArg (Chain.mixed e α) he
  rw [Chain.mixed_sub _ _ (hg.comp (Cartesian.longitudinal 2).contDiff) contDiff_const,
    Chain.mixed_sub _ _ (hs.comp (Cartesian.longitudinal 2).contDiff)
      contDiff_const] at hw
  exact congrArg (fun u => ‖u‖^2) (congrFun hw z)

theorem shift_deriv (hg : ContDiff ℝ ∞ g) (w : State)
    (hM : ∀ k : ℕ, k ≤ 6 → ∀ x, ‖iteratedDeriv k g x‖ ≤ M) :
    ∀ k : ℕ, k ≤ 6 → ∀ x,
      ‖iteratedDeriv k (g - fun _ => w) x‖ ≤ M + ‖w‖ := by
  intro k hk x
  rw [iteratedDeriv_sub ((contDiff_infty.mp hg k).contDiffAt (x := x)) contDiffAt_const]
  refine (norm_sub_le _ _).trans (add_le_add (hM k hk x) ?_)
  have he (n : ℕ) : iteratedDeriv (n+1) (fun _ : ℝ => w) = fun _ => 0 := by
    induction n with
    | zero => rw [iteratedDeriv_succ,iteratedDeriv_zero,deriv_const']
    | succ n ih => rw [iteratedDeriv_succ,ih,deriv_const']
  cases k with
  | zero => rw [iteratedDeriv_zero]
  | succ n => rw [he,norm_zero]; exact norm_nonneg _

theorem uniform_energy (w : State) (D M : ℝ) (H : Set State) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : ℝ → State, ContDiff ℝ ∞ g →
      (∀ x, D ≤ |x| → g x = w) → (∀ x, g x ∈ H) →
      (∀ k : ℕ, k ≤ 6 → ∀ x, ‖iteratedDeriv k g x‖ ≤ M) →
      SliceBound ax Cauchy.Native.volume (fun _ => w) H
        (g ∘ Cartesian.longitudinal 2) 0 B := by
  obtain ⟨B,hB,energy⟩ := GraphSlice.uniform D (M+‖w-rest‖) univ
  refine ⟨B,hB,?_⟩
  intro g hg tail hH hM
  have hg' : ContDiff ℝ ∞ (g - fun _ => w-rest) := hg.sub contDiff_const
  have ht (x) (hx : D ≤ |x|) : (g - fun _ => w-rest : ℝ → State) x = rest := by
    simp only [Pi.sub_apply,tail x hx]
    abel
  have hb := energy _ hg' ht (fun _ => mem_univ _)
    (shift_deriv hg _ hM)
  refine ⟨fun _ => hH _,?_⟩
  simp_rw [shift_density hg w]
  exact hb.2

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.uniform_energy

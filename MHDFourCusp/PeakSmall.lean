import MHDFourCusp.PeakVelocity
import MHDFourCusp.OrderOpenPair

/-!
# All velocity jets tend uniformly to zero on the fixed support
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

theorem Local.bound (h : Local V) (n : ℕ) :
    ∃ C : ℝ, ∀ x, |iteratedDeriv n V x| ≤ C := by
  have hs : HasCompactSupport (iteratedDeriv n V) := by
    induction n with
    | zero => rw [iteratedDeriv_zero]; exact h.compact
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hc := (contDiff_infty.mp h.smooth n).continuous_iteratedDeriv n le_rfl
  obtain ⟨C,hC⟩ := (hs.isCompact_range hc).exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨C,fun x => by simpa only [id,Real.norm_eq_abs] using hC _ (mem_range_self x)⟩

theorem path_iterated (hu : Local U) (hv : Local V) (t x : ℝ) (n : ℕ) :
    iteratedDeriv n (path U V t) x =
      t*iteratedDeriv n U x + t^2*iteratedDeriv n V x := by
  have u := (contDiff_infty.mp hu.smooth n).contDiffAt (x := x)
  have v := (contDiff_infty.mp hv.smooth n).contDiffAt (x := x)
  have a : ContDiffAt ℝ n (t • U) x := contDiffAt_const.smul u
  have b : ContDiffAt ℝ n (t^2 • V) x := contDiffAt_const.smul v
  change iteratedDeriv n (t • U + t^2 • V) x = _
  rw [iteratedDeriv_add a b,iteratedDeriv_const_smul u,iteratedDeriv_const_smul v,
    smul_eq_mul,smul_eq_mul]

def Small (n : ℕ) (η : ℝ) (V : ℝ → ℝ) := ∀ k ≤ n, ∀ x, |iteratedDeriv k V x| < η

theorem path_small (hu : Local U) (hv : Local V) (n : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ t in 𝓝 (0:ℝ), Small n η (path U V t) := by
  suffices h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k : Fin (n+1), ∀ x,
      |iteratedDeriv k.val (path U V t) x| < η from
    h.mono fun _ ht k hk => ht ⟨k,Nat.lt_succ_of_le hk⟩
  apply eventually_all.mpr
  intro k
  obtain ⟨A,a⟩ := hu.bound k.val
  obtain ⟨B,b⟩ := hv.bound k.val
  have c : Continuous (fun t : ℝ => |t| * A + |t^2| * B) := by fun_prop
  have e : ∀ᶠ t in 𝓝 (0:ℝ), |t| * A + |t^2| * B < η :=
    c.continuousAt.eventually_lt continuousAt_const (by simpa using he)
  filter_upwards [e] with t ht x
  rw [path_iterated hu hv]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans ?_) ht
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (a x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (b x) (abs_nonneg _))

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Local.bound
#print axioms MHDFourCusp.MHD.General.OnePeak.path_iterated
#print axioms MHDFourCusp.MHD.General.OnePeak.path_small

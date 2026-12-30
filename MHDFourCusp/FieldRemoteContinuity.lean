import MHDFourCusp.FieldRemoteShape

/-!
# Continuity of the actual initial jets for the whole remote family
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

namespace Remote
open Bump (ψ q)

abbrev Parameter := ↥(Icc (0:ℝ) (1/2))

def satellite (x : ℝ) := pair 1 x + pair ratio x

theorem satellite_smooth : ContDiff ℝ ∞ satellite :=
  (pair_smooth 1).add (pair_smooth ratio)

theorem affine (n : ℕ) (θ x : ℝ) :
    iteratedDeriv n (profile θ) x =
      iteratedDeriv n (copy ell 0) x + θ * iteratedDeriv n satellite x := by
  have g := (contDiff_infty.mp satellite_smooth n).contDiffAt (x := x)
  have f := (contDiff_infty.mp (copy_smooth ell 0) n).contDiffAt (x := x)
  change iteratedDeriv n (copy ell 0 + θ • satellite) x = _
  have k : ContDiffAt ℝ n (θ • satellite) x := contDiffAt_const.smul g
  rw [iteratedDeriv_add f k,iteratedDeriv_const_smul g,smul_eq_mul]

theorem iterated_pulse (θ : ℝ) (n : ℕ) :
    iteratedDeriv n (pulse (profile θ)) =
      fun x => iteratedDeriv n (profile θ) x • Prescribed.acoustic 1 0 := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero,iteratedDeriv_zero]
    funext x
    rw [pulse,Prescribed.pair,Prescribed.acoustic_split,Pi.zero_apply,zero_smul,add_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    have h := (contDiff_infty.mp (smooth θ) (n+1)).differentiable_iteratedDeriv n
      (by exact_mod_cast Nat.lt_succ_self n)
    exact ((h x).hasDerivAt.smul_const _).deriv

theorem jets (n : ℕ) :
    Continuous (jet (fun t : Parameter => (shape t.property).plane) n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : Parameter × ℝ => iteratedDeriv n (pulse (profile z.1)) z.2
  simp_rw [iterated_pulse,affine]
  have f := (contDiff_infty.mp (copy_smooth ell 0) n).continuous_iteratedDeriv n le_rfl
  have g := (contDiff_infty.mp satellite_smooth n).continuous_iteratedDeriv n le_rfl
  exact ((f.comp continuous_snd).add
    ((continuous_subtype_val.comp continuous_fst).mul (g.comp continuous_snd))).smul continuous_const

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.satellite_smooth
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.affine
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.iterated_pulse
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.jets

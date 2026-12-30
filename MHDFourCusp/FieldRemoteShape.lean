import MHDFourCusp.FieldRemoteCompression

/-!
# The same jets at every point near both extremal slopes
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

variable {x θ : ℝ}

theorem same_near (θ : ℝ) (h : |x| < 1/1000) :
    profile θ =ᶠ[𝓝 x] copy ell 0 := by
  filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const h] with y hy
  exact (core θ hy.le).1

theorem same_jets (θ η : ℝ) (h : |x| < 1/1000) (n : ℕ) :
    iteratedDeriv n (profile θ) x = iteratedDeriv n (profile η) x := by
  suffices e : iteratedDeriv n (profile θ) =ᶠ[𝓝 x] iteratedDeriv n (profile η) from
    e.eq_of_nhds
  induction n with
  | zero =>
    rw [iteratedDeriv_zero,iteratedDeriv_zero]
    exact (same_near θ h).trans (same_near η h).symm
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    exact ih.deriv

theorem third (θ : ℝ) : 0 < deriv (deriv (deriv (profile θ))) point := by
  rw [(same_near θ point_near).deriv.deriv.deriv.eq_of_nhds]
  exact core_third

theorem shape (h : θ ∈ Icc (0:ℝ) (1/2)) : Shape (profile θ) point :=
  ⟨smooth θ,compact θ,even θ,point_range.1,strict h,third θ⟩

theorem support (θ x : ℝ) (hx : 51/100 < |x|) : pulse (profile θ) x = 0 := by
  simp [pulse,Prescribed.pair,Prescribed.acoustic_zero,outside θ hx.le]

theorem leading (θ : ℝ) : commonTime (profile θ) point = commonTime ψ q := by
  rw [commonTime,commonTime,amplitude]
  rfl

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.same_near
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.same_jets
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.third
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.shape
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.support
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.leading

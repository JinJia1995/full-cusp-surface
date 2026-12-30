import MHDFourCusp.FieldRemoteMargin
import MHDFourCusp.FieldAtCritical

/-!
# Comparing the whole fast and slow surfaces while changing the remote amplitudes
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

open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)
variable {θ a ε K C t : ℝ} {T : SurfaceData}

/-- A uniform comparison, including the two endpoints. The order in
the remaining band of width O(ε) is not specified. -/
structure Comparison (θ a ε K : ℝ) (T : SurfaceData) : Prop where
  error : ∀ i j : Family, i.branch = 1 → j.branch = -1 → ∀ y z,
    |T i y-T j z - commonTime ψ q * signal θ| ≤ K*ε
  equal : ∀ i j : Family, i.branch = 1 → j.branch = -1 → ∀ y z,
    T i y = T j z → |θ-a| ≤ 2*K/rate a*ε
  fast : 2*K/rate a*ε < a-θ → Earlier T 1 (-1) (rate a*(a-θ)/2)
  slow : 2*K/rate a*ε < θ-a → Earlier T (-1) 1 (rate a*(θ-a)/2)
  without : θ = 0 → Earlier T 1 (-1) (rate a*a/2)
  with_bumps : θ = 1/2 → Earlier T (-1) 1 (rate a*(1/2-a)/2)

theorem compare (h : θ ∈ Icc (0:ℝ) (1/2)) (ha : a ∈ Ioo (0:ℝ) (1/2))
    (hz : sigma (profile a) point b₀ = 0) (hk : 0 < K) (he : 0 < ε)
    (hs : 2*K/rate a*ε < min a (1/2-a))
    (per : ∀ i, TorusPeriodic (T i)) (reg : ∀ i, Continuous (T i))
    (tr : Transition (profile θ) point b₀ ε K C T t) : Comparison θ a ε K T := by
  have hr := rate_pos ha.1
  obtain ⟨l,r⟩ := time_distance h ha hz
  have fast : 2*K/rate a*ε < a-θ → Earlier T 1 (-1) (rate a*(a-θ)/2) := by
    intro lt
    obtain ⟨p,d⟩ := outside_band hk he ha.1 lt
    have e := l (sub_pos.mp p).le
    exact ((tr.at_critical per reg he d (mul_pos hr p)).1 e).weaken (by linarith only [e])
  have slow : 2*K/rate a*ε < θ-a → Earlier T (-1) 1 (rate a*(θ-a)/2) := by
    intro lt
    obtain ⟨p,d⟩ := outside_band hk he ha.1 lt
    have e := r (sub_pos.mp p).le
    exact ((tr.at_critical per reg he d (mul_pos hr p)).2 e).weaken (by linarith only [e])
  refine ⟨?_,?_,fast,slow,?_,?_⟩
  · intro i j hi hj y z
    rw [← shift h]
    exact (tr.pairs i j hi hj y z).critical he
  · intro i j hi hj y z eq
    have g := (tr.pairs i j hi hj y z).critical he
    rw [eq,sub_self,zero_sub,abs_neg,abs_le] at g
    have hp := mul_pos hk he
    by_contra! lt
    rcases lt_abs.mp lt with u|v
    · obtain ⟨p,d⟩ := outside_band hk he ha.1 u
      linarith only [d,hp,g.2,r (sub_pos.mp p).le]
    · rw [neg_sub] at v
      obtain ⟨p,d⟩ := outside_band hk he ha.1 v
      linarith only [d,hp,g.1,l (sub_pos.mp p).le]
  · intro eq
    rw [eq,sub_zero] at fast
    exact fast (lt_min_iff.mp hs).1
  · intro eq
    rw [eq] at slow
    exact slow (lt_min_iff.mp hs).2

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.compare

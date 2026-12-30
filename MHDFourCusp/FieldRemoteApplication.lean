import MHDFourCusp.FieldRemoteComparison
import MHDFourCusp.FieldRemoteContinuity
import MHDFourCusp.FieldOrders
import MHDFourCusp.FieldCompact

/-!
# Reversing the order on a whole family of compatible three-dimensional balls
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

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200

/-- The core, all of its jets and the leading travel times are the same
throughout this compact family. The threshold in ε is independent of θ,
so a single compatible perturbation is allowed at both endpoints. -/
theorem formation_remote (m : ℕ) :
    (∀ θ ∈ Icc (0:ℝ) (1/2), Shape (profile θ) point ∧
      (∀ x, 0 ≤ profile θ x) ∧ (∀ x, 51/100 ≤ |x| → profile θ x = 0) ∧
      (∀ x, |x| < 1/1000 → ∀ n,
        iteratedDeriv n (profile θ) x = iteratedDeriv n (profile 0) x) ∧
      profile θ point = ell * ψ q ∧ deriv (profile θ) point = -Bump.m ∧
      commonTime (profile θ) point = commonTime ψ q ∧
      sigma (profile θ) point b₀ = commonTime ψ q * signal θ) ∧
    sigma (profile 0) point b₀ < 0 ∧ 0 < sigma (profile (1/2)) point b₀ ∧
    ∃ a ∈ Ioo (0:ℝ) (1/2), 0 < rate a ∧
      (∀ θ ∈ Icc (0:ℝ) (1/2), sigma (profile θ) point b₀ = 0 ↔ θ = a) ∧
    ∃ d : PlaneBounds, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ θ : Parameter, ∃ t y x l R G U,
      PlaneResult b₀ (pulse (profile θ)) ε ρ d
        (prediction (shape θ.property) critical_mem) t y x l R G U ∧
      BallWith (fun T _ => Comparison θ a ε K T)
        b₀ point ε ρ A K (max m 16) N P (profile θ) d
        (prediction (shape θ.property) critical_mem) t x l := by
  letI : CompactSpace Parameter := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨a,ha,zero⟩ := signal_zero
  have hz := (zero a (Ioo_subset_Icc_self ha)).mpr rfl
  have hr := rate_pos ha.1
  obtain ⟨_,C,_,d,K,hK,ρ₀,hρ₀,N₀,hN₀,go⟩ :=
    transition_compact m (I := Parameter) (V := fun θ => profile θ) (q := fun _ => point)
      (fun θ => shape θ.property) jets (fun θ => support θ)
  refine ⟨fun θ h => ⟨shape h,nonnegative h.1,fun _ => outside θ,fun _ g => same_jets θ 0 g,
    (values θ).1,(values θ).2,leading θ,shift h⟩,
    signs.1,signs.2,a,ha,hr,zero,d,K,hK,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hn
  obtain ⟨P,hP,all⟩ := go N hn
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,e,he,get⟩ := all ρ hρ
  have hm := lt_min ha.1 (sub_pos.mpr ha.2)
  have hk : 0 < 2*K/rate a := by positivity
  refine ⟨A,hA,min e (min a (1/2-a)/(2*K/rate a)),lt_min he (div_pos hm hk),?_⟩
  intro ε hε θ
  obtain ⟨small,cut⟩ := lt_min_iff.mp hε.2
  rw [lt_div_iff₀ hk,mul_comm] at cut
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := get ε ⟨hε.1,small⟩ θ ⟨b₀,critical_mem⟩
  exact ⟨t,y,x,l,R,G,U,plane,ball.improve fun _ _ per reg _ =>
    compare θ.property ha hz hK hε.1 cut per reg⟩

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.formation_remote

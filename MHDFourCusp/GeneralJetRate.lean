import MHDFourCusp.GeneralJetVariables
import MHDFourCusp.GeneralJetSource

/-!
# Time derivatives of the three physical label jets

The identities hold locally at a physical point. The rate in an
individual chart uses both labels at fixed time. Commutation with
time differentiation uses smoothness only in the physical and
characteristic variables.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set Triple
open PlaneEquations (Point Scalar Field CharacteristicAt SolutionAt pulled amplitude)
open Interaction (spacing graph)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Point}
    {b ε : ℝ} {U : Field} {x : Scalar} {i : Family}

theorem lifted_rate {f : Point → E} {g : Variables → E} {v : Point → Variables}
    {r : ℝ} (hv : ContDiffAt ℝ ∞ v q) (hg : ContDiffAt ℝ ∞ g (v q))
    (he : ∀ᶠ y in 𝓝 q, dir (1,0) f y = r • g (v y)) :
    lift (0,1) (dir (1,0) f) q = r • Triple.map g (lift (0,1) v q) := by
  have hh : dir (1,0) f =ᶠ[𝓝 q] fun y => r • (g ∘ v) y := he
  rw [lift_congr _ hh,lift_smul _ _ (hg.comp q hv),lift_comp _ hv hg]

theorem physical_rates (hp : SolutionAt b U (graph x q)) (hr : CharacteristicAt i U x q)
    (hx : ContDiffAt ℝ ∞ x q) (hu : ContDiffAt ℝ ∞ U (graph x q)) (he : ε ≠ 0) :
    let w := lift (0,1) (nonlinear U x ε) q
    lift (0,1) (dir (1,0) (amplitude i U x)) q = ε^2 • Triple.map (sourceV i) w ∧
    lift (0,1) (dir (1,0) (spacing x)) q = ε • Triple.map (sourceJ i) w ∧
    lift (0,1) (dir (1,0) (pulled U x)) q = ε • Triple.map (sourceU i) w := by
  have hn := nonlinear_smooth ε hx hu hp.admissible
  have hs := source_smooth i (z := nonlinear U x ε q) hp.admissible
  have hg : ContinuousAt (graph x) q := continuousAt_fst.prodMk_nhds hx.continuousAt
  have hh : ∀ᶠ y in 𝓝 q, SolutionAt b U (graph x y) ∧ CharacteristicAt i U x y :=
    (hg.eventually hp.near).and hr.near
  exact ⟨lifted_rate hn hs.1 (hh.mono fun _ h => rate_v h.1 h.2 he),
    lifted_rate hn hs.2.1 (hh.mono fun _ h => rate_J h.1 h.2 he),
    lifted_rate hn hs.2.2 (hh.mono fun _ h => rate_U h.1 h.2 he)⟩

theorem rate_bound {f : Point → E} {g : Variables → E} {v : Point → Variables}
    {u : Triple Variables} {r C D : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hf : lift (0,1) (dir (1,0) f) q = r • Triple.map g u)
    (hv : ContDiffAt ℝ ∞ v q) (hg : ContDiffAt ℝ ∞ g (v q))
    (h₁ : ‖Triple.map g u - Triple.map g (lift (0,1) v q)‖ ≤ C * ‖u - lift (0,1) v q‖)
    (h₂ : ‖u - lift (0,1) v q‖ ≤ D*ε) :
    ‖lift (0,1) (dir (1,0) f) q - r • lift (0,1) (g ∘ v) q‖ ≤ C*D*(r*ε) := by
  rw [hf,lift_comp _ hv hg,← smul_sub,norm_smul,Real.norm_of_nonneg hr]
  refine (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ hC)) hr).trans_eq ?_
  ring

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.physical_rates

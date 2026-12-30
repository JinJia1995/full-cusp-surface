import MHDFourCusp.CollarRestartJets

/-! One fixed longitudinal slab width and one short clock scale cover
every point reached by the trial displacement estimate. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.CollarRoof
open Cusp Cusp.Cartesian Cusp.FullAtlas Set Filter Topology
open scoped Topology

theorem short_tent_point {r ρ C : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      3*ε^50 < ρ ∧ ∀ s c : ℝ, ∀ p : Space 2,
        time 2 p-s ∈ Ioc 0 (2*ε^50) →
        |longitudinal 2 p-c| ≤ C*(ε^26+ε^49) →
        p ∈ patchZone s c r (3*ε^50) := by
  have e₁ : ∀ᶠ ε : ℝ in 𝓝 0, 3*ε^50 < ρ :=
    (continuousAt_const.mul (continuousAt_id.pow 50)).eventually_lt continuousAt_const
      (by simpa using hρ)
  have e₂ : ∀ᶠ ε : ℝ in 𝓝 0, 2*ε^50 < r/4 :=
    (continuousAt_const.mul (continuousAt_id.pow 50)).eventually_lt continuousAt_const
      (by simpa using (show 0 < r/4 by positivity))
  have e₃ : ∀ᶠ ε : ℝ in 𝓝 0, C*(ε^26+ε^49) < r/2 :=
    (continuousAt_const.mul ((continuousAt_id.pow 26).add (continuousAt_id.pow 49))).eventually_lt continuousAt_const
      (by simpa using (show 0 < r/2 by positivity))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds e₁,
    eventually_nhdsWithin_of_eventually_nhds e₂,
    eventually_nhdsWithin_of_eventually_nhds e₃,self_mem_nhdsWithin] with
    ε hρ' htime hspace he
  refine ⟨hρ',?_⟩
  intro s c p ht hx
  have hp : 0 < ε^50 := pow_pos he 50
  change s < time 2 p ∧ time 2 p < s + min (3*ε^50) ((r-|longitudinal 2 p-c|)/2)
  refine ⟨by linarith only [ht.1],?_⟩
  rw [add_min,lt_min_iff]
  constructor <;> linarith only [ht.2,htime,hx,hspace,hp]

end MHDFourCusp.CollarRoof
end
#print axioms MHDFourCusp.CollarRoof.short_tent_point

import MHDFourCusp.Development

/-!
# Vanishing spacing excludes an interior point

Only a neighborhood of the incoming ray is required. The normalized
pressure identity gives gradient blow-up by the chain rule.
-/

set_option autoImplicit false
namespace MHDFourCusp.Cauchy
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open Set Filter
open scoped Topology
noncomputable section

variable {P : FullBoundary.Problem 2 MHD.State} {T X : ℝ} {y : Y 2}

/-- Each piece through the path comes from the prescribed Cauchy problem.
The witness may depend on the point of the incoming path. -/
structure Pinch (P : FullBoundary.Problem 2 MHD.State) (T X : ℝ) (y : Y 2) where
  positive : 0 < T
  Φ : ℝ → ℝ → ℝ
  a : ℝ → ℝ
  ℓ : MHD.Row
  ref : MHD.State
  center : Tendsto (fun t => Φ t (a t)) (𝓝[<] T) (𝓝 X)
  spacing : Tendsto (fun t => deriv (Φ t) (a t)) (𝓝[<] T) (𝓝[>] 0)
  incoming : ∀ᶠ t in 𝓝[<] T, DifferentiableAt ℝ (Φ t) (a t) ∧
    ∃ d : Development P, event t (Φ t (a t)) y ∈ d.dom ∧
      ∀ᶠ b in 𝓝 (a t), ℓ (d.sol (event t (Φ t b) y) - ref) = b

namespace Pinch
variable (c : Pinch P T X y)

def path (t : ℝ) : Space 2 := event t (c.Φ t (c.a t)) y

theorem path_limit : Tendsto c.path (𝓝[<] T) (𝓝 (event T X y)) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  exact ((ht.smul tendsto_const_nhds).add
    (c.center.smul tendsto_const_nhds)).add tendsto_const_nhds

theorem inside (d : Development P) (hd : Greatest d) :
    ∀ᶠ t in 𝓝[<] T, c.path t ∈ d.dom ∧ 0 < time 2 (c.path t) := by
  filter_upwards [c.incoming, Ioo_mem_nhdsLT c.positive] with t h ht
  obtain ⟨d',hin,_⟩ := h.2
  exact ⟨(hd d').1 hin, by simpa [path] using ht.1⟩

theorem pressure_identity (d : Development P) (hd : Greatest d) :
    ∀ᶠ t in 𝓝[<] T, deriv (c.Φ t) (c.a t) *
      c.ℓ (Chain.directional e (some 0) d.sol (c.path t)) = 1 := by
  filter_upwards [c.incoming, c.inside d hd] with t h live
  obtain ⟨hx, f, hf, row⟩ := h
  let curve (b : ℝ) := event t (c.Φ t b) y
  have hcurve : HasDerivAt curve (deriv (c.Φ t) (c.a t) • e (some 0)) (c.a t) :=
    ((hx.hasDerivAt.smul_const (e (n := 2) (some 0))).const_add
      (t • e none)).add_const (liftY y)
  have heq : (fun b => c.ℓ (d.sol (curve b) - c.ref)) =ᶠ[𝓝 (c.a t)] id := by
    have near := hcurve.continuousAt.tendsto.eventually
      (eventually_mem_set.mpr (f.nhds_of_pos hf live.2))
    filter_upwards [row, near] with b hb hb'
    rw [(hd f).2 hb']
    exact hb
  have hdif := ((d.smooth _ live.1).contDiffAt
    (world_nhds live.2)).differentiableAt (by simp)
  have du := hdif.hasFDerivAt.comp_hasDerivAt (c.a t) hcurve
  have dr := c.ℓ.hasFDerivAt.comp_hasDerivAt (c.a t) (du.sub_const c.ref)
  have hone := dr.unique ((hasDerivAt_id _).congr_of_eventuallyEq heq)
  simpa only [Chain.directional, path, curve, Function.comp_apply, map_smul,
    smul_eq_mul] using hone

theorem gradient_blowup (d : Development P) (hd : Greatest d) :
    Tendsto (fun t => ‖Chain.directional e (some 0) d.sol (c.path t)‖)
      (𝓝[<] T) atTop := by
  have inv := c.spacing.inv_tendsto_nhdsGT_zero
  apply tendsto_atTop.2
  intro b
  filter_upwards [inv.eventually (eventually_gt_atTop (‖c.ℓ‖ * b)),
    c.pressure_identity d hd] with t hbig ht
  let z := Chain.directional e (some 0) d.sol (c.path t)
  have hi : (deriv (c.Φ t) (c.a t))⁻¹ = c.ℓ z := inv_eq_of_mul_eq_one_right ht
  change ‖c.ℓ‖ * b < (deriv (c.Φ t) (c.a t))⁻¹ at hbig
  rw [hi] at hbig
  have bound : c.ℓ z ≤ ‖c.ℓ‖ * ‖z‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (c.ℓ.le_opNorm z))
  exact (lt_of_mul_lt_mul_left (hbig.trans_le bound) (norm_nonneg _)).le

include c in
theorem on_boundary (d : Development P) (hd : Greatest d) :
    event T X y ∈ frontier d.dom ∧ event T X y ∉ d.dom := by
  have ht : 0 < time 2 (event T X y) := by simpa using c.positive
  have outside := blowup_excludes d ht c.path_limit (c.gradient_blowup d hd)
  have cl := mem_closure_of_tendsto c.path_limit ((c.inside d hd).mono fun _ h => h.1)
  exact ⟨⟨cl, fun h => outside (interior_subset h)⟩, outside⟩

end Pinch
end
end MHDFourCusp.Cauchy

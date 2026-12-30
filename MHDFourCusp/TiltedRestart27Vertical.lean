import MHDFourCusp.TiltedRestart27Pole
import MHDFourCusp.TiltedRestart27Columns

/-!
# Exclusion in the greatest development at the actual limiting angle

At fixed physical time the contact position need not yet be identical
for the approximations. We first pass the signed pressure compression
to the limit at its fixed target position, and only then let the time
increase to the limiting contact.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology FullBoundary
open FullAtlas (event)
open FullCover (Angles)
open PressureRows (D db)
open PressureWord.Top.Joint.Fiber (poleCost poleCost_continuous poleCost_zero)
open scoped ContDiff

variable {ε τ t₀ X c C L : ℝ} {ξ : ℕ → Space → State} {η : Space → State}
  {d : ∀ i : ℕ, Development (perturbedProblem ε (ξ i))}
  {v : Development (perturbedProblem ε η)} {y : Angles} {ℓ : State →L[ℝ] ℝ}

theorem vertical_exclusion (positive : 0 < τ)
    (mem : ∀ t ∈ Ico (0:ℝ) τ, event t X y ∈ v.dom)
    (pole : Tendsto (fun t => ℓ (D db v.sol (event t X y))) (𝓝[<] τ) atTop) :
    event τ X y ∈ frontier v.dom ∧ event τ X y ∉ v.dom ∧
      Tendsto (fun t => ‖D db v.sol (event t X y)‖) (𝓝[<] τ) atTop := by
  let γ := fun t => event t X y
  have line : Continuous γ := by
    unfold γ FullAtlas.event
    fun_prop
  have target : Tendsto γ (𝓝[<] τ) (𝓝 (event τ X y)) :=
    line.continuousAt.continuousWithinAt
  have pos : 0 < Cartesian.time 2 (event τ X y) := by rw [FullAtlas.time_event]; exact positive
  have no : event τ X y ∉ v.dom := by
    intro hp
    have reg := (v.smooth _ hp).contDiffAt (world_nhds pos)
    have con := (reg.fderiv_right (m := 0) (by simp)).continuousAt
    have lim := ℓ.continuous.continuousAt.tendsto.comp ((con.tendsto.comp target).eval_const db)
    exact not_tendsto_atTop_of_tendsto_nhds lim pole
  have cl := mem_closure_of_tendsto target (eventually_of_mem (Ico_mem_nhdsLT positive) mem)
  refine ⟨⟨cl,fun h => no (interior_subset h)⟩,no,tendsto_atTop.2 ?_⟩
  intro M
  filter_upwards [pole.eventually (eventually_gt_atTop (‖ℓ‖*M))] with t high
  let w := D db v.sol (event t X y)
  have bound : ℓ w ≤ ‖ℓ‖ * ‖w‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (ℓ.le_opNorm w))
  exact (lt_of_mul_lt_mul_left (high.trans_le bound) (norm_nonneg _)).le

theorem vertical_pole {T Y : ℕ → ℝ}
    (hc : 0 < c) (hC : 0 < C) (hL : 0 < L) (he : 0 < ε) (start : t₀ < τ)
    (time : Tendsto T along (𝓝 τ)) (position : Tendsto Y along (𝓝 X))
    (der : ∀ t ∈ Ioo t₀ τ, Tendsto (fun i => fderiv ℝ (d i).sol (event t X y))
      along (𝓝 (fderiv ℝ v.sol (event t X y))))
    (prices : ∀ t ∈ Ioo t₀ τ, ∀ᶠ i in along,
        1 ≤ poleCost c C L ε (T i-t) (X-Y i) * ℓ (D db (d i).sol (event t X y))) :
    (∀ t ∈ Ioo t₀ τ, 1 ≤ poleCost c C L ε (τ-t) 0 * ℓ (D db v.sol (event t X y))) ∧
      Tendsto (fun t => ℓ (D db v.sol (event t X y))) (𝓝[<] τ) atTop := by
  let cost := fun t => poleCost c C L ε (τ-t) 0
  have bound (t) (ht : t ∈ Ioo t₀ τ) : 1 ≤ cost t * ℓ (D db v.sol (event t X y)) := by
    have move := ((poleCost_continuous c C L ε).tendsto _).comp
      ((time.sub_const t).prodMk_nhds (position.const_sub X))
    change Tendsto (fun i => poleCost c C L ε (T i-t) (X-Y i))
      along (𝓝 (poleCost c C L ε (τ-t) (X-X))) at move
    rw [sub_self] at move
    have projection := (ℓ.continuous.tendsto _).comp ((der t ht).eval_const db)
    exact ge_of_tendsto (move.mul projection) (prices t ht)
  have pos (t) (ht : t ∈ Ioo t₀ τ) : 0 < cost t := by
    unfold cost poleCost
    have h := sub_pos.mpr ht.2
    exact mul_pos hC (add_pos_of_pos_of_nonneg (mul_pos he h)
      (Real.rpow_nonneg (by have := le_of_lt h; positivity) _))
  have low : Tendsto cost (𝓝[<] τ) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,eventually_of_mem (Ioo_mem_nhdsLT start) pos⟩
    have h : Tendsto (fun t => t) (𝓝[<] τ) (𝓝 τ) := nhdsWithin_le_nhds
    have hh := ((poleCost_continuous c C L ε).tendsto _).comp
      ((h.const_sub τ).prodMk_nhds (tendsto_const_nhds (x := (0:ℝ))))
    change Tendsto cost (𝓝[<] τ) (𝓝 (poleCost c C L ε (τ-τ) 0)) at hh
    rwa [sub_self,poleCost_zero] at hh
  refine ⟨bound,tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp low)⟩
  filter_upwards [Ioo_mem_nhdsLT start] with t ht
  exact (inv_le_iff_one_le_mul₀ (pos t ht)).mpr (by rw [mul_comm]; exact bound t ht)

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.vertical_exclusion
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.vertical_pole

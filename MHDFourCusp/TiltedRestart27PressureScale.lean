import MHDFourCusp.TiltedRestart27Minimum
import MHDFourCusp.TiltedMovingTube

/-!
# Physical pressure maxima and the two-sided gradient scale

The comparison holds on a fixed physical subinterval about the
contact point. The center of the gradient estimate varies with time.
In particular it is not replaced by the eventual contact position.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label D db)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)

theorem Budget.pressure_scale (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ l H V : ℝ, 0 < l ∧ 0 < H ∧ 0 < V ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {q₀ : Chart} {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z t, t ∈ Ico t₀ (t₀+T z) →
        let d := coreWidth i k w.Δ*ε^6
        let P := fun x => D db u.sol (event t x z)
        let e := ((fixedEigen i).scaled ε).ℓ
        ∃ m, Tube.Minimizes (h.spacingAt z t) r m ∧
          let xc := h.longitudeAt z t m
          |xc-label (Y z)| ≤ V*(t₀+T z-t) ∧ |xc-label (Y z)| < d/256 ∧
          ∀ x, |x-label (Y z)| < d/8 →
            let cost := ε*(t₀+T z-t)+|x-xc|^((2:ℝ)/3)
            e (P x) ≤ e (P xc) ∧ l*ε ≤ cost*‖P x‖ ∧ cost*‖P x‖ ≤ H*ε := by
  obtain ⟨V,hV,locate⟩ := w.minimum_pressure i hk M
  obtain ⟨l,H,hl,hH,measure⟩ := w.cartesian i hk M
  have width := coreWidth_pos i hk w.hΔ
  have small : ∀ᶠ e : ℝ in 𝓝 0, V*(2*e^44) < coreWidth i k w.Δ/256 :=
    (show ContinuousAt (fun e : ℝ => V*(2*e^44)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp; positivity)
  refine ⟨l,H,V,hl,hH,hV,?_⟩
  filter_upwards [locate,measure,small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with ε choose price tiny hε
  change 0 < ε at hε
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right src row init z t ht d P e
  obtain ⟨m,hm,v,maximal⟩ := choose h started hr left right src row init z t ht
  refine ⟨m,hm,?_⟩
  intro xc
  have dt := (h.duration z).2
  have shift : |xc-label (Y z)| < d/256 := by
    have cost : t₀+T z-t ≤ 2*ε^50 := by linarith only [ht.1,dt]
    refine (v.trans (mul_le_mul_of_nonneg_left cost hV.le)).trans_lt ?_
    dsimp only [d]
    linarith only [mul_lt_mul_of_pos_right tiny (pow_pos hε 6)]
  refine ⟨v,shift,?_⟩
  intro x hx cost
  have hd : 0 < d := mul_pos width (pow_pos hε 6)
  have near : |x-xc| < Tube.radius (tubeLow i k) r := by
    have hscale : 2*d ≤ tubeLow i k/3*(r/2)^3 := by
      dsimp only [d]
      rw [← mul_assoc]
      exact coreWidth_scale hk w.hΔ ((h.trial z).right.trans_eq right)
    unfold Tube.radius Tube.lower
    rw [abs_sub_comm xc] at shift
    linarith only [hscale,hx,shift,hd,abs_sub_le x (label (Y z)) xc]
  have hcost : 0 < cost :=
    add_pos_of_pos_of_nonneg (mul_pos hε (sub_pos.mpr ht.2)) (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨_,lower,upper⟩ := (price h started hr left right src row init z t ht m hm).2 x near
  refine ⟨maximal x (hx.trans (by linarith only [hd] : d/8 < d)),?_,?_⟩
  · rw [mul_comm cost]
    exact (div_le_iff₀ hcost).mp lower
  rw [mul_comm cost]
  exact (le_div_iff₀ hcost).mp upper

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.pressure_scale

import MHDFourCusp.TiltedChartCritical
import MHDFourCusp.TiltedChartLiftBounds
import MHDFourCusp.TiltedChartLiftGerm
import MHDFourCusp.TiltedChartAngularTaylor

/-!
# Propagation from a single angular entrance jet

The constant in the fourth-order estimate may depend on the tilted
budget, which is chosen *after* the slope bound. Taylor's remainder
absorbs that constant into a smaller amplitude threshold. In particular
it does not enter the price used to choose the slope bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullCover (Angles Slope)
open PressureRows (Chart Axis dy)
open FullBoundary (Problem Development)
open FullLeaves
open History (angleFrom liftAngle speed)

/-- Every regular slice obeys the physical angular estimates. This is
stronger than testing at critical labels on a cofinal set of slices. -/
theorem Budget.angular_of_entry (v : Budget) (i : Family) (w : Prices)
    (hD : 0 < w.D) {D₀ : ℝ} (hD₀ : 0 ≤ D₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q₀ : Chart} {a b : Strip.Point 2} {p : Slope} {z : Angles} {t₀ r κ : ℝ}
      (d : Trial u q₀ t₀ i ε (fun y : Icc a b => speed κ p (offset z y)) v),
      (∀ j : Axis, Function.Periodic d.q.Φ ((2*Real.pi) • dy j)) →
      0 < κ → κ ≤ 1/12 → ‖p‖ ≤ κ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      d.T ≤ (51/49)*ε^50 →
      (∀ θ : Angles, ∀ l ∈ Icc (a 0) (b 0),
        History.AngularEntry (liftedSpacing d.q t₀) (0,θ,l) (w.K/2) (D₀*ε^53)) →
      ∀ s ∈ Ico 0 d.T, ∀ x, Well.inWell x → ∀ l ∈ Icc (-r) r,
        History.AngularBlocks (liftedSpacing d.q t₀) (Well.H κ s p x,liftAngle z x,l)
          w.K (w.D*ε^52) := by
  obtain ⟨C,hC,bounds⟩ := v.lift_bounds i
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,bounds,
    History.angular_taylor w.high hD hD₀ hC] with ε he bound grow
  intro P u q₀ a b p z t₀ r κ d per hk hκ hp hr left right lo up duration entry s hs x hx l hl
  obtain ⟨y,hy,eq,hc⟩ := History.angle_label lo up z hx (a := l) (by rwa [left,right])
  rw [← hy,← eq,History.well_time hc]
  let g := speed κ p (angleFrom z y)
  have rate : 1/2 ≤ g ∧ g ≤ 2 := FullCover.torus_rate hk hκ hp _
  have hg : 0 < g := (by norm_num : (0:ℝ) < 1/2).trans_le rate.1
  have live := mul_lt_mul_of_pos_right hs.2 hg
  have cap : s*g ≤ 4*ε^50 := by
    have upper := mul_le_mul_of_nonneg_left rate.2 hs.1
    linarith only [upper,hs.2,duration,pow_nonneg he.1.le 50]
  have small : s*g ≤ 4 := cap.trans (by
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ he.1.le he.2.le (n := 50))
      (by norm_num : (0:ℝ) ≤ 4))
  have along (t : ℝ) (ht : t ∈ Icc 0 (s*g)) :=
    bound d per hk hκ hp hr left right lo up y hc t ht.1
      (ht.2.trans small) (ht.2.trans_lt live)
  exact grow ⟨mul_nonneg hs.1 hg.le,cap⟩ (fun t ht => (along t ht).1)
    (entry _ _ ⟨y.property.1 0,y.property.2 0⟩)
    (fun t ht => History.AngularGrowth.of_iterated (along t ht).1 (along t ht).2)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.angular_of_entry

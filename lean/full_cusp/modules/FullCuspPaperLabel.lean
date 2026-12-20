import FullCuspPaperTube

/-!
# Retaining the minimizer on a smaller amplitude strip

Choose the label radius before the time window. The Lipschitz estimate
for the minimum involves a chart bound chosen later. Instead, compare
the spacing at time t and the final label with its value at contact.
The quadratic lower bound then controls the displacement of the label
using only constants of the plane wave.
-/
namespace Cusp.FullClock
open Set Cartesian SimpleWave Branch FullCurrent FullAtlas FullAtlas.Cuts
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}

set_option maxHeartbeats 700000 in
theorem Setup.paper_label (g : Setup A D B Ω f w x₀ ℓ) (r : ℝ) (hr : 0 < r)
    (hr' : r ≤ g.win.r/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {τ : ℝ} {N : ℕ} {center radius : ℝ}
      {b : FrameData g N center radius (32*τ)} {J : Init E} {K ν C lo hi : ℝ}
      (s : Foliation b J K ν C) (hτ : 0 < 32*τ) (hT : 32*τ < Plane.T w x₀)
      (tight : 32*τ ≤ g.shapeTol),
      s.PaperTube hτ hT tight lo hi → τ ≤ δ →
      (∀ y, |T s.covered y - Plane.T w x₀| ≤ τ/2) →
      (∀ y, |(chart s.covered).center y| ≤ r/4) →
      ∀ y, ∀ t ∈ Icc (Plane.T w x₀ - τ) (T s.covered y),
        |(s.geometry hτ hT tight).A s.covered y t| < r := by
  have hk := g.win.lower
  have hc := g.ref.positive
  refine ⟨(g.win.m/2/2*(r/2)^2)/(2*(4*g.ref.c)),by positivity,?_⟩
  intro τ N center radius b J K ν C lo hi s hτ hT tight tube short close small y t ht
  let G := s.geometry hτ hT tight
  let h := s.covered
  let a := (chart h).center y
  have tc : t ∈ Geometry.last h y := tube.last y ht
  have abs_a : |a| ≤ r/4 := small y
  have ha : a ∈ Icc (-G.r) G.r :=
    abs_le.mp (abs_a.trans ((by linarith only [hr] : r/4 ≤ r).trans hr'))
  have upper : pos h 1 t y a ≤ G.B*(T h y-t) := by
    have inc : pos h 1 t y a - pos h 1 (T h y) y a ≤ G.B*(T h y-t) := by
      rw [G.spacing_formula tc ha,G.spacing_formula (Geometry.final_mem h y) ha]
      exact ((G.strip (pick h y)).increment (early h y t tc)
        ((G.strip (pick h y)).top_mem y) ht.2 ha).2
    have zero : pos h 1 (T h y) y a = 0 := (chart h).zero y
    rwa [zero,sub_zero] at inc
  have gap : T h y - t ≤ 2*τ := by
    linarith only [ht.1,(abs_le.mp (close y)).2,hτ]
  have budget : G.B*(T h y-t) ≤ G.k/2*(r/2)^2 := by
    have cap : τ*(2*G.B) ≤ G.k/2*(r/2)^2 := (le_div_iff₀ (mul_pos two_pos G.fast)).mp short
    exact (mul_le_mul_of_nonneg_left gap G.fast.le).trans (by
      rw [show G.B*(2*τ) = τ*(2*G.B) by ring]
      exact cap)
  have sq : (a-G.A h y t)^2 ≤ (r/2)^2 := by
    apply le_of_mul_le_mul_left _ (half_pos G.convex)
    exact (le_add_of_nonneg_right (mul_nonneg G.slow.le (sub_nonneg.mpr ht.2))).trans
      ((G.quadratic_bounds tc ha).1.trans (upper.trans budget))
  have delta : |a-G.A h y t| ≤ r/2 := by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_pos (half_pos hr)] using Real.sqrt_le_sqrt sq
  change |G.A h y t| < r
  rw [abs_lt]
  constructor <;> linarith only [abs_le.mp abs_a,abs_le.mp delta,hr]

end
end Cusp.FullClock

#print axioms Cusp.FullClock.Setup.paper_label

import MHDFourCusp.OrderControl

/-!
# All prescribed spatial orders on the regular graph

The derivative is taken before restriction to the graph. This is
the quantity needed to recover pointwise control on every fraction
of the graph without differentiating its height repeatedly.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {r θ ε D B m L : ℝ} {n N : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V : Field}

def Estimate (N : ℕ) (ε F : ℝ) (p : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile) :=
  ∀ {R θ V}, Interior ε T R → Higher N ε R θ V (planeLift U) →
    IntegrableOn (squares R 0 (raw N (V-planeLift U))) cylinder →
    IntegrableOn (squares R θ (raw N (V-planeLift U))) cylinder ∧
    energy R θ (raw N (V-planeLift U)) ≤ F*(ε^p)⁻¹*energy R 0 (raw N (V-planeLift U))

theorem high_energy (N : ℕ) (hr : 0 < r) :
    ∃ (F : ℝ) (p : ℕ), 0 < F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x → Estimate N ε F p T U := by
  obtain ⟨B,m,L,n,hB,_,hL,h⟩ := regular_reference N hr
  obtain ⟨c,hc,Q,hQ,hb⟩ := closed_ball
  obtain ⟨A,hA,ht⟩ := tame (isCompact_closedBall rest c) (convex_closedBall rest c)
    hb.positive N (planePower N) hL.le
  let M := sumCost (Orders N) (1/2) Q (A*(1+N))
  have hm : 0 < M := sumCost_pos _ (by norm_num) hQ (by positivity)
  obtain ⟨p,hp⟩ := uniform_damping (by positivity : 0 < M*(B+1)) horizon_pos
  refine ⟨8*Q/(1/2),p+losses N*N*2,by positivity,?_⟩
  filter_upwards [h,hp,nearby_uniform hc L] with ε he power hs D C T U τ a x g R θ V hi b i0
  have d := assemble hb ht hA hs.1 hs.2.1 hs.2.2 hB (he g) g.formation.regular hi b
  have hh := power τ (time_range g)
  rw [← constant_scale] at hh
  rw [pow_add]
  exact d.estimate hb (upper_time hs.1 g hi) (pow_pos hs.1 p) hh i0

theorem energy_nonneg (N : ℕ) (W : Field) (R : ℝ → ℝ) (θ : ℝ) :
    0 ≤ energy R θ (raw N W) :=
  integral_nonneg (fun _ => squareSum_nonneg _ _)

theorem at_zero (N : ℕ) (W : Field) (R : ℝ → ℝ) :
    squares R 0 (raw N W) = fun z => ∑ i : Orders N, ‖spaceJet i.2 W (event 0 z)‖^2 := by
  ext z
  simp only [squares,squareSum,raw,push_event,zero_mul]

end MHDFourCusp.MHD.CartesianEnergy
end

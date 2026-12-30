import MHDFourCusp.RegularReference

/-!
# A second reference on every complete plane slice before first contact

The original spacelike graph falls below the first time at infinity.
Use the actual plane evolution from the same data for the independent
horizontal comparison. The spacing estimate is transported on identical
rays, including at points outside the original graph.
-/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.RegularCost.Horizontal
open MHD PlaneRays PlaneFlow Regional Set Filter Topology Family
open scoped ContDiff

variable {D r ε H B : ℝ} {K : Set State} {U V : PlaneRays.Profile}
    {T : ℝ → ℝ} {A C τ a x : Family → ℝ} {i : Family} {z : PlaneFlow.Point}

theorem constant_slope (b : ℝ) : Slope (fun _ => b) := by
  intro x y
  rw [sub_self]
  positivity

theorem earliest (g : Ready ε 1 D r C T U τ a x) (i : Family) : τ rightFast ≤ τ i := by
  by_cases hi : i = rightFast
  · rw [hi]
  exact (g.formation.endpoints.separation.first hi).le

theorem cap (g : Ready ε 1 D r C T U τ a x) : τ rightFast < horizon/ε :=
  (g.tops.contact rightFast).symm.trans_lt (g.tops.horizon_bound _)

theorem reference_exists (g : Ready ε 1 D r C T U τ a x) :
    ∃ V, Regular (fun _ => τ rightFast) V ε := by
  obtain ⟨K,B,c⟩ := g.control
  refine regular_union (K := K) (constant_slope _) (fun _ => g.first_positive) ?_
  intro z hz
  obtain ⟨s,hs,ht⟩ := exists_between (show z.1 < τ rightFast from hz.2)
  have reach : Reach ε (fun _ => s) :=
    g.formation.reach g.small c g.initial g.tops.before g.separated contDiff_const
      (constant_slope _) (fun _ => hz.1.trans_lt hs) ⟨s,0,fun _ _ => rfl⟩
      (fun _ => ht.le.trans (le_max_right _ _)) (fun i => ht.trans_le (earliest g i))
  have he := g.formation.endpoints.separation.positive
  obtain ⟨S,W,h,bound,larger⟩ :=
    reach.cap (div_pos horizon_pos he) (fun _ => ht.trans (cap g))
  exact ⟨W z,S,W,h,(c.estimate S W h bound).bg,⟨hz.1,hs.trans (larger _)⟩,rfl⟩

theorem matching (g : Ready ε 1 D r C T U τ a x)
    (v : Regular (fun _ => τ rightFast) V ε)
    (bg : Background (fun _ => τ rightFast) V 1 K)
    (hz : Below (fun _ => τ rightFast) z) (hi : |α V i z| ≤ 18) :
    let y := α V i z
    let w := (z.1,X U i (z.1,y))
    Below T w ∧ α U i w = y ∧ w.2 = z.2 ∧
      Bootstrap.J (X U) (α U) i w = Bootstrap.J (X V) (α V) i z := by
  intro y w
  have k := g.formation.attained i z.1 y ⟨hz.1,hz.2.trans_le (earliest g i)⟩ hi
  have k' := attained_of_label bg i hz
  have eq := k.same_position_of_regular k' g.formation.background bg g.formation.regular v
  refine ⟨k.below,k.inverse,eq.trans ((bg.velocity i).at_end hz),?_⟩
  unfold Bootstrap.J Bootstrap.q
  rw [show α U i w = y from k.inverse]
  exact k.same_spacing_of_regular k' g.formation.background bg g.formation.regular v

/-- The stronger time weight with the genuine family time is still
available. The minimum of the times is used only in the scalar ODE. -/
theorem transfer (g : Ready ε 1 D r C T U τ a x)
    (v : Regular (fun _ => τ rightFast) V ε)
    (bg : Background (fun _ => τ rightFast) V 1 K)
    (hw : ∀ i, Weighted ε (A i) i T U (τ i)) (i : Family) :
    Weighted ε (A i) i (fun _ => τ rightFast) V (τ i) := by
  intro z hz ht hi
  obtain ⟨inside,inv,_,same⟩ := matching g v bg hz hi
  rw [← same]
  exact hw i _ inside ht (by rw [inv]; exact hi)

theorem reserve (g : Ready ε 1 D r C T U τ a x)
    (hw : ∀ i, Weighted ε (A i) i (fun _ => τ rightFast) V (τ i))
    {h : ℝ} (hh : ε^50/2 ≤ h) (hz : Below (lowered (fun _ => τ rightFast) h) z)
    (ht : 73 ≤ z.1) (hi : |α V i z| ≤ 18) :
    ε*(|τ rightFast-z.1|+ε^50) ≤ 5*A i*Bootstrap.J (X V) (α V) i z := by
  have he := g.formation.endpoints.separation.positive
  have hp := (half_pos (pow_pos he 50)).trans_le hh
  have hx : z.1 < τ rightFast-h := hz.2
  have ht' := hx.trans (sub_lt_self _ hp)
  rw [abs_of_pos (sub_pos.mpr ht')]
  have hl := mul_le_mul_of_nonneg_left
    (show τ rightFast-z.1+ε^50 ≤ 5*(τ i-z.1) by linarith only [hx,hh,hp,earliest g i]) he.le
  linarith only [hw i z ⟨hz.1,ht'⟩ ht hi,hl]

end MHDFourCusp.RegularCost.Horizontal
end
#print axioms MHDFourCusp.RegularCost.Horizontal.reference_exists
#print axioms MHDFourCusp.RegularCost.Horizontal.transfer
#print axioms MHDFourCusp.RegularCost.Horizontal.reserve

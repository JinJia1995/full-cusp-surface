import MHDFourCusp.TiltedChartWallMargin

/-!
# Uniform geometry of an old pressure cut

The two given physical bands and the *narrow* chart suffice to cover
the support of the cut. The only points not accounted for by exterior
jets lie on its constant-in-X plateau. The wall and plateau widths do
not depend on the particular old time or on the angular coordinate.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Set Filter Topology

variable {ε W l r a b κ γ : ℝ}

theorem wall_threshold (C κ D : ℝ) (hκ : 0 < κ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 ∧
      ε^20 ≤ (ε^8/16)/4 ∧ D*(ε^26 + ε^41) ≤ ε^20/2 ∧
      2*C*ε^3 ≤ min (1/4) (κ/8) := by
  have hw : ∀ᶠ ε : ℝ in 𝓝 0, ε^12 < 1/64 :=
    (show ContinuousAt (fun x : ℝ => x^12) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have hd : ∀ᶠ ε : ℝ in 𝓝 0, D*(ε^6 + ε^21) < 1/2 :=
    (show ContinuousAt (fun x : ℝ => D*(x^6 + x^21)) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [threshold C κ hκ,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds hw,
    eventually_nhdsWithin_of_eventually_nhds hd,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with ε h he h₁ h₂ h₃
  change 0 < ε at he
  change ε < 1 at h₃
  refine ⟨he,h₃.le,?_,?_,h⟩
  · linarith only [mul_le_mul_of_nonneg_left h₁.le (pow_nonneg he.le 8)]
  · linarith only [mul_le_mul_of_nonneg_left h₂.le (pow_nonneg he.le 20)]

theorem plateau (hw : ε^20 ≤ W/4) {x : ℝ} (hx : x ∈ Icc (l-ε^20) (r+ε^20)) :
    |x-(l+r)/2| ≤ (r-l)/2+W/4 :=
  abs_le.mpr ⟨by linarith only [hw,hx.1],by linarith only [hw,hx.2]⟩

/-- The central sampling alternative is given with an actual label.
In particular the cutoff may already be varying on both outer bands. -/
theorem cut_coverage {X : ℝ → ℝ} (ab : a ≤ b) (hX : ContinuousOn X (Icc a b))
    (hw : ε^20 ≤ W/4) (left : |X a-l| ≤ ε^20/2) (right : |X b-r| ≤ ε^20/2)
    {x : ℝ} (hx : |x-(l+r)/2| ≤ (r-l)/2+W) :
    (|x-l| ≤ W ∨ |x-r| ≤ W) ∨
      (|x-(l+r)/2| ≤ (r-l)/2+W/4 ∧ ∃ v ∈ Icc a b, X v = x) := by
  have ep : 0 ≤ ε^20 := by positivity
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  by_cases hL : x ≤ l+W
  · exact Or.inl (Or.inl (abs_le.mpr ⟨by linarith only [h₁],by linarith only [hL]⟩))
  by_cases hR : r-W ≤ x
  · exact Or.inl (Or.inr (abs_le.mpr ⟨by linarith only [hR],by linarith only [h₂]⟩))
  have ha : X a ≤ x := by linarith only [hL,(abs_le.mp left).2,hw,ep]
  have hb : x ≤ X b := by linarith only [hR,(abs_le.mp right).1,hw,ep]
  exact Or.inr ⟨plateau hw ⟨by linarith only [hL,hw,ep],by linarith only [hR,hw,ep]⟩,
    intermediate_value_Icc ab hX ⟨ha,hb⟩⟩

/-- The fixed exterior bands about the comparison endpoints really lie
in the half-width inner cylinders about the angular entrance endpoints. -/
theorem inside_cylinder {scale center x : ℝ} (hscale : ε^8/2 ≤ scale)
    (hw : ε^20 ≤ (ε^8/16)/4) (shift : |center-l| ≤ ε^20/2)
    (hx : |x-l| ≤ scale/8) : |x-center| ≤ scale/2 := by
  rw [abs_sub_comm] at shift
  exact (abs_sub_le x l center).trans
    (by linarith only [hscale,hw,shift,hx,show 0 ≤ ε^8 by positivity])

variable {E Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Y]
  {V V' : ℝ → E} {Q Q' : ℝ → Y} {p p' : ℝ → ℝ} {v₀ : E}

/-- Reserve a second factor two of spectral room at the old cut.
This stability estimate needs no upper bound for the normal pressure. -/
theorem Pencil.perturb {x : ℝ} (h : Pencil V p Q v₀ γ κ x)
    (hγ : 0 < γ) (hκ : 0 < κ) (state : dist (V' x) (V x) ≤ κ)
    (normal : |p' x-p x| ≤ γ/4) (transverse : ‖Q' x-Q x‖ ≤ κ*γ/4) :
    Pencil V' p' Q' v₀ (γ/2) (2*κ) x := by
  have hp := (abs_le.mp normal).1
  refine ⟨by linarith only [hγ,hp,h.slope],?_,?_⟩
  · exact (dist_triangle _ (V x) _).trans (by linarith only [state,h.state])
  · have add := norm_add_le (Q' x-Q x) (Q x)
    rw [sub_add_cancel] at add
    linarith only [add,transverse,h.ratio,mul_le_mul_of_nonneg_left hp hκ.le,
      mul_le_mul_of_nonneg_left h.slope hκ.le,mul_nonneg hκ.le hγ.le]

end MHDFourCusp.MHD.GraphVector.FixedWall
end

#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.wall_threshold
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.cut_coverage
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.Pencil.perturb

import MHDFourCusp.TiltedLocalUnique
import MHDFourCusp.TiltedTail
import MHDFourCusp.CylinderExhaustion

/-!
# Uniqueness with a flat graph and constant initial tails

Finite propagation from the rest state gives constant tails throughout
a forward overlap. The periodic lift then has compact range, so the
solutions only need to be admissible pointwise.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphStep
open Cusp FullShear PressureEnergy CartesianEnergy Set
open Cauchy.Native (ax period pos)
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R : ℝ → ℝ} {D δ : ℝ} {U V : Field} {z : Point} {J : Set Aux}

/-- A forward-only version of the comparison with rest. -/
theorem OnBand.tail (u : OnBand R δ J U) (hR : ContDiff ℝ ∞ R)
    (flat : ∀ x, D ≤ |x| → deriv R x = 0)
    (data : ∀ x : Space, D ≤ |x 0| → U (event (R (x 0)) x) = rest)
    (hz : z ∈ band R δ) (hx : D + (7/4*δ+1) ≤ |axis z|) : U z = rest := by
  let t := clock z - R (axis z)
  let d := 7/4*δ + 1
  have hd : 0 < d := by dsimp [d]; linarith [hz.1,hz.2]
  have init (y : Point) (hy : |axis y - axis z| ≤ d) (ha : clock y = R (axis z)) :
      U y = rest := by
    have h : D ≤ |axis y| := by
      rw [abs_sub_comm] at hy
      change D + d ≤ _ at hx
      linarith [abs_sub_abs_le_abs_sub (axis z) (axis y)]
    have eq := data (Cartesian.spaceProj 2 y) h
    change U (event (R (axis y)) (Cartesian.spaceProj 2 y)) = rest at eq
    rw [Tail.flat_interval hR flat hx hy,← ha,event_of_point] at eq
    exact eq
  rcases hz.1.eq_or_lt with e|ht
  · exact init z (by simpa using hd.le) (sub_eq_zero.mp e.symm)
  let p := event t 0
  let f := Tail.recenter z p 1
  have hf : f p = z := by simp [f,Tail.recenter]
  have time (q) : clock (f q) - R (axis z) = clock q := by
    simp only [f,Tail.recenter,p,t,map_add,map_smul,map_sub,clock_event,one_smul]
    abel
  have space (q) : |axis (f q) - axis z| = |axis q| := by
    simp only [f,Tail.recenter,p,map_add,map_smul,map_sub,axis_event,one_smul,
      Pi.zero_apply,sub_zero,add_sub_cancel_left]
  have h : (U ∘ f) p = rest := by
    refine Tail.origin_unique (t := t) (d := d) ht
      (by dsimp [t,d]; linarith [hz.2]) (u.smooth.comp (Tail.recenter_smooth _ _ _)) ?_ ?_
    · intro q hq hq'
      have hy : f q ∈ band R δ := by
        change clock (f q) - R (axis (f q)) ∈ Icc 0 δ
        rw [Tail.flat_interval hR flat hx (show |axis (f q)-axis z| ≤ d by rwa [space]),time]
        exact ⟨hq.1,hq.2.trans hz.2⟩
      have he := u.equation _ hy
      exact ⟨he.1,Tail.recenter_equation (u.smooth.differentiable (by simp) _) he⟩
    · intro q hq hq'
      exact init _ (by rw [space]; exact hq') (sub_eq_zero.mp ((time _).trans hq))
  rwa [Function.comp_apply,hf] at h

theorem OnBand.compact (u : OnBand R δ domain U) (hR : ContDiff ℝ ∞ R)
    (flat : ∀ x, D ≤ |x| → deriv R x = 0)
    (data : ∀ x : Space, D ≤ |x 0| → U (event (R (x 0)) x) = rest) :
    ∃ J : Set Aux, IsCompact J ∧ J ⊆ domain ∧ OnBand R δ J U := by
  let L := D + (7/4*δ+1)
  let H := Icc 0 δ ×ˢ cell L
  let f := fun p : ℝ × Space => encode R U (event p.1 p.2)
  let w : Aux := Aug.pair rest 0
  have hh : IsCompact H := isCompact_Icc.prod isCompact_Icc
  have hf : Continuous f := by
    have hc : Continuous (encode R U) := continuous_iff_continuousAt.mpr
      fun _ => (encode_smooth hR u.smooth.contDiffAt).continuousAt
    exact hc.comp Box.event_cont
  refine ⟨insert w (f '' H),(hh.image hf).insert w,?_,u.smooth,u.periods,?_,u.equation⟩
  · rintro _ (rfl|⟨⟨t,x⟩,hx,rfl⟩)
    · obtain ⟨ρ,hρ,h⟩ := safe_ball
      exact pair_mem h (Metric.mem_closedBall_self hρ.le) (by norm_num)
    · exact (u.at_encoded (z := event t x) hR (Subset.refl _) (by rw [clock_event]; exact hx.1)).1
  intro z hz
  by_cases hx : L ≤ |axis z|
  · have hd : D ≤ |axis z| := by dsimp [L] at hx; linarith [hz.1,hz.2]
    rw [u.tail hR flat data hz hx,flat _ hd]
    exact mem_insert _ _
  apply mem_insert_of_mem
  have per (i) : Function.Periodic (encode R U) (ax.period i) := by
    rw [Cauchy.Native.ax,Cartesian.axes_period]
    exact encode_periodic R u.periods i
  let q := shift (-R) z
  obtain ⟨x,hx₀,hx',he,-⟩ := Cartesian.spatial_pair zero_lt_one pos per per q
  have hxq : x 0 = axis z := hx₀.trans (shift_axis _ _)
  have ht : clock q ∈ Icc 0 δ := by
    rw [show q = shift (-R) z from rfl,shift_clock,Pi.neg_apply,← sub_eq_add_neg]
    exact hz
  refine ⟨(clock q,x),⟨ht,mem_cell.mpr ⟨by change |x 0| ≤ L; rw [hxq]; exact le_of_not_ge hx,hx'⟩⟩,?_⟩
  change encode R U q = encode R U (event (clock q) x) at he
  change encode R U (event (clock q) x) = _
  rw [← he,encode,show q = shift (-R) z from rfl,neg_shift,shift_axis]

theorem forward_unique_flat (hR : ContDiff ℝ ∞ R)
    (flat : ∀ x, D ≤ |x| → deriv R x = 0)
    (data : ∀ x : Space, D ≤ |x 0| → U (event (R (x 0)) x) = rest)
    (u : OnBand R δ domain U) (v : OnBand R δ domain V) (h : SameTrace R U V) :
    EqOn U V (band R δ) := by
  obtain ⟨J,hj,hs,a⟩ := u.compact hR flat data
  exact forward_unique_one_compact hR hj hs a v h

theorem glue_flat (hR : ContDiff ℝ ∞ R) (hd : 0 < δ)
    (flat : ∀ x, D ≤ |x| → deriv R x = 0)
    (data : ∀ x : Space, D ≤ |x 0| → U (event (R (x 0)) x) = rest)
    (u : OnBand R δ domain U) (v : OnBand R δ domain V) (h : SameTrace R U V) :
    ∃ F : Field, ContDiff ℝ ∞ F ∧ periodic F ∧
      (∀ z, clock z ≤ R (axis z) + δ → F z = U z) ∧ (∀ z, R (axis z) ≤ clock z → F z = V z) := by
  obtain ⟨J,hj,hs,a⟩ := u.compact hR flat data
  exact glue_one_compact hR hd hj hs a v h

end MHDFourCusp.MHD.GraphStep


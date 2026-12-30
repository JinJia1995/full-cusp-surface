import MHDFourCusp.OrderScalarMinimum
import MHDFourCusp.OrderAcousticGap

/-!
# Choice of four localization radii before prescribing the order
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

/-- The support neighborhoods and the centers are fixed for every time order. -/
structure Layout (I : Family → Set ℝ) (a : Family → ℝ) where
  radius : Family → ℝ
  pos : ∀ i, 0 < radius i
  inside : ∀ i x, |x-a i| ≤ radius i → x ∈ I i
  bounded : ∀ i, I i ⊆ Ioo (-1) 1
  disjoint : ∀ i j, i ≠ j → Disjoint (I i) (I j)

variable {I : Family → Set ℝ} {a : Family → ℝ} {i j : Family} {x : ℝ}

theorem layout_exists (ho : ∀ i, IsOpen (I i)) (ha : ∀ i, a i ∈ I i)
    (hb : ∀ i, I i ⊆ Ioo (-1) 1) (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j)) :
    Nonempty (Layout I a) := by
  choose δ pos inc using fun i => Metric.isOpen_iff.mp (ho i) (a i) (ha i)
  refine ⟨⟨fun i => δ i / 2,fun i => half_pos (pos i),?_,hb,hd⟩⟩
  intro i x hx
  apply inc i
  rw [Metric.mem_ball,Real.dist_eq]
  exact lt_of_le_of_lt hx (half_lt_self (pos i))

variable (l : Layout I a)

include l in
theorem Layout.center (i : Family) : a i ∈ I i :=
  l.inside i _ (by simpa using (l.pos i).le)

def Layout.chart (i : Family) (x : ℝ) := (l.radius i)⁻¹ * (x-a i)

def Layout.piece (i : Family) (x : ℝ) := l.radius i * shape (l.chart i x)

theorem Layout.piece_smooth (i : Family) : ContDiff ℝ ∞ (l.piece i) :=
  contDiff_const.mul (shape_smooth.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem Layout.piece_zero (i : Family) : l.piece i (a i) = 0 := by
  simp [piece,chart,shape_zero]

theorem Layout.piece_deriv (i : Family) (x : ℝ) :
    HasDerivAt (l.piece i) (slope (l.chart i x)) x := by
  have e : HasDerivAt (l.chart i) (l.radius i)⁻¹ x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const (a i)).const_mul (l.radius i)⁻¹)
  convert ((shape_deriv (l.chart i x)).comp x e).const_mul (l.radius i) using 1
  rw [mul_left_comm,mul_inv_cancel₀ (l.pos i).ne',mul_one]

theorem Layout.off (h : x ∉ I i) : l.piece i =ᶠ[𝓝 x] fun _ => 0 := by
  have hx : l.radius i < |x-a i| := lt_of_not_ge (fun w => h (l.inside i _ w))
  have hn : ∀ᶠ z : ℝ in 𝓝 x, l.radius i < |z-a i| :=
    (isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)).mem_nhds hx
  filter_upwards [hn] with t ht
  rw [piece,shape_out,mul_zero]
  rw [chart,abs_mul,abs_inv,abs_of_pos (l.pos i),inv_mul_eq_div,le_div_iff₀ (l.pos i)]
  linarith only [ht,l.pos i]

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.layout_exists
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.center
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.piece_smooth
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.piece_zero
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.piece_deriv
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.off

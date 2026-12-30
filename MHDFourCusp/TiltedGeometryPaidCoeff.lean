import MHDFourCusp.TiltedGeometryBalance
import MHDFourCusp.TiltedPrimalPaidWindow
import MHDFourCusp.PressureGeoCost
import MHDFourCusp.PressureGeoFormScaled
import MHDFourCusp.PressureUnitPrices

/-! The geometric form depends on the physical coefficient curve, not
on derivatives of the commuted column. We can estimate its cost on the
uncommuted curve even when the test is the highest affine word. -/

set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Chart Eigen Axis D dy db clockChange)
open PressureEnergy (Graph Col)
open Divergence (dt)
open Top (entranceWordColumn)
open scoped ContDiff

/-- The top slope penalty transforms with exactly the same two
amplitude factors as the other geometric squares. -/
theorem geometry_density_units (N n : ℕ) (w : Q) (p ε J : ℝ)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hJ : 0 ≤ J) :
    StripNorm.density N n J w p ≤
      StripNorm.density N n J (SmallDensity.scaled ε w) p / ε^2 := by
  have hpos : 0 ≤ ‖w.1‖^2 + p^2 + J * StripNorm.state w := by
    have hs : 0 ≤ StripNorm.state w :=
      add_nonneg (sq_nonneg _) (Equivalence.sq_nonnegative _)
    positivity
  have he₂ : 0 ≤ 1 - ε^2 := sub_nonneg.mpr (by
    simpa only [one_pow] using pow_le_pow_left₀ he.le he₁ 2)
  have hi : StripNorm.density N n J (SmallDensity.scaled ε w) p =
      StripNorm.density N n J w p * ε^2 +
        (1 - ε^2) * (‖w.1‖^2 + p^2 + J * StripNorm.state w) := by
    simp only [StripNorm.density,StripNorm.base,StripNorm.state,SmallDensity.scaled,
      Equivalence.sq,Fin.sum_univ_two,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
      Real.norm_eq_abs,sq_abs,smul_eq_mul]
    split_ifs <;> ring
  rw [hi]
  exact (le_div_iff₀ (pow_pos he 2)).mpr (le_add_of_nonneg_right (mul_nonneg he₂ hpos))

def geometryCoefficient (q : Chart) (H : Point → Col) (p : Point) : ℝ :=
  let c₀ := Top.c q p
  GeoFlux.coefficients
    (GeoFlux.forms c₀ (Top.A q p) ((Top.base q).curve H p) ((Top.base q).S p))
    c₀ (Geometry.variation q p) (H p)

theorem geometry_coefficient_unscaled (q : Chart) (H : Point → Col) (p : Point)
    (w : Q) (φ : ℝ) (N n : ℕ) (m D P L B : ℝ) {K : Set Q}
    (hq : Smooth q p) (hh : H p = StripNorm.column w)
    (hv : StripNorm.GeoRange (symbols q.e) K D P)
    (hs : StripNorm.GeoFormCost (symbols q.e) Top.form K D P L)
    (hL : 0 ≤ L) (hk : state q p ∈ K)
    (hd : ∀ j, ‖gradient (state q) p j‖ ≤ D) (hJ : q.J p ≤ 1)
    (hb : |Top.dJ q p .a| ≤ Real.sqrt (2*B) * Real.sqrt (q.J p))
    (hm : 0 < m) (hi : m ≤ q.J p) :
    |geometryCoefficient q H p| ≤
      Hierarchy.geoCost P L B * m ^ (-(1:ℝ)/2) * StripNorm.density N n (q.J p) w φ := by
  have ht : GeometryCost.Setup (fun _ : Unit => q.J p) (fun _ => Top.c q p)
      (fun _ => Geometry.variation q p) (fun _ => Hierarchy.forms q [] p)
      P L (Real.sqrt (2*B)) :=
    ⟨hs.nonneg,hL,Real.sqrt_nonneg _,fun _ => rfl,
      fun _ => Hierarchy.geo_bounds hq hv hk hd hJ,
      fun _ => Hierarchy.forms_cost hq hs hk hd [],fun _ => hb⟩
  unfold geometryCoefficient
  rw [hh]
  exact ht.coefficients hm (hi.trans hJ) (fun _ => hi) () N n w φ

/-- Five inverse amplitudes suffice for the geometric forms. The two
further factors convert the unscaled geometric squares, including the
top slope term, to the actual density. -/
theorem geometry_coefficient_scaled (q : Chart) (H : Point → Col) (p : Point)
    (w : Q) (φ : ℝ) (N n : ℕ) (m ε D P L B : ℝ) {e : Eigen} {K : Set Q}
    (hq : Smooth q p) (hh : H p = StripNorm.column w)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε) (hD : 0 ≤ D)
    (hv : StripNorm.GeoRange (symbols e) K D P)
    (hs : StripNorm.GeoFormCost (symbols e) Top.form K D P L)
    (hL : 0 ≤ L) (hk : state q p ∈ K)
    (hd : ∀ j, ‖gradient (state q) p j‖ ≤ D) (hJ : q.J p ≤ 1)
    (hb : |Top.dJ q p .a| ≤ Real.sqrt (2*B) * Real.sqrt (q.J p))
    (hm : 0 < m) (hi : m ≤ q.J p) :
    |geometryCoefficient q H p| ≤
      Hierarchy.geoCost P L B / ε^7 * m ^ (-(1:ℝ)/2) *
        StripNorm.density N n (q.J p) (SmallDensity.scaled ε w) φ := by
  have hv' : StripNorm.GeoRange (symbols q.e) K D (P/ε) := by
    rw [heq]
    exact geo_range_scaled hv hD he he₁
  have hs' : StripNorm.GeoFormCost (symbols q.e) Top.form K D (P/ε) (L/ε^4) := by
    rw [heq]
    exact geo_form_cost_scaled hs hD he he₁
  have hc := Hierarchy.geoCost_change_units P L B (ε⁻¹) ((one_le_inv₀ he).mpr he₁)
    hs.nonneg hL
  have hprice : Hierarchy.geoCost (P / ε) (L / ε^4) B ≤
      (ε⁻¹)^5 * Hierarchy.geoCost P L B := by
    rw [div_eq_inv_mul,div_eq_inv_mul,← inv_pow]
    exact hc
  have hprice₀ : 0 ≤ Hierarchy.geoCost P L B :=
    GeometryCost.multiplier_nonneg _ hs.nonneg hL (Real.sqrt_nonneg _)
  have hbase : 0 ≤ StripNorm.density N n (q.J p) w φ :=
    (StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ (hm.le.trans hi))
  have hu := geometry_density_units N n w φ ε (q.J p) he he₁ (hm.le.trans hi)
  have hbound := geometry_coefficient_unscaled q H p w φ N n m D (P/ε) (L/ε^4) B
    hq hh hv' hs' (div_nonneg hL (by positivity)) hk hd hJ hb hm hi
  refine hbound.trans ?_
  exact (mul_le_mul
    (mul_le_mul_of_nonneg_right hprice (Real.rpow_nonneg hm.le _))
    hu hbase (by positivity)).trans_eq (by ring)

theorem geometry_coefficient_word (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word) (N : ℕ) (m ε D P L B : ℝ)
    {e : Eigen} {K : Set Q}
    (ht : t dt = 1)
    (hinv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hq : Smooth q (affineClock t d₀ g x))
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε) (hD : 0 ≤ D)
    (hv : StripNorm.GeoRange (symbols e) K D P)
    (hs : StripNorm.GeoFormCost (symbols e) Top.form K D P L)
    (hL : 0 ≤ L) (hk : state q (affineClock t d₀ g x) ∈ K)
    (hd : ∀ j, ‖gradient (state q) (affineClock t d₀ g x) j‖ ≤ D)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hb : |Top.dJ q (affineClock t d₀ g x) .a| ≤
      Real.sqrt (2*B) * Real.sqrt (q.J (affineClock t d₀ g x)))
    (hm : 0 < m) (hi : m ≤ q.J (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    |geometryCoefficient q (entranceWordColumn q t d₀ g α) (F x)| ≤
      Hierarchy.geoCost P L B / ε^7 * m ^ (-(1:ℝ)/2) * pulledScaledRaw q F ε N α x := by
  intro F
  exact geometry_coefficient_scaled q (entranceWordColumn q t d₀ g α) (F x)
    (pulledStateJet q F α x) (pulledPositionJet q F α x) N α.length m ε D P L B hq
    (Top.entranceWordColumn_germ q t d₀ g α x ht hinv).self_of_nhds
    he he₁ heq hD hv hs hL hk hd hJ hb hm hi

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end

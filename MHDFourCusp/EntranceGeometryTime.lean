import MHDFourCusp.TiltedGeometryTimeSingleton
import MHDFourCusp.EntranceGeometryTests

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen D Axis dy clockChange)
open Divergence (dt)
open scoped ContDiff

/-- Pay the actual explicit-spacing time term of the geometric balance
with the physical row/polarization product and the already tested Z.
The weak column does not pay a separate inverse amplitude here. -/
theorem entrance_geometric_time_paid
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m P A : ℝ)
    {e : Eigen} {ε M L : ℝ} {K : Set Q}
    (hm : 0 < m) (he₀ : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (ha : 0 < α.length) (hN : α.length ≤ N) (ht : t dt = 1)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ₁ : q.J (affineClock t d₀ g x) ≤ 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hc : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hA : 0 ≤ A)
    (hmetric : ∀ u v : State, |metric (q.U (affineClock t d₀ g x)) u v| ≤ A*(‖u‖*‖v‖)) :
    let F := affineClock t d₀ g
    let p := F x
    let c := Top.c q p
    let u := Top.entranceWordColumn q t d₀ g α p
    let a := fun i : Axis => t x * D (dy i) g x
    let η := ∑ i, |a i|
    let S := pulledScaledSize q F ε N m x
    let G := Real.sqrt (L * StripNorm.testedCost M L)*S
    m ^ (2*power α) * |GeoFlux.source c (Top.A q p) u (explicitJTimeRows c (clockInput a u))| ≤
      m ^ (-(1/2 : ℝ)) * (2*A*G*((1+P*η)*S+η*((P+5*P^4)*S))) := by
  intro F p c u a η S G
  let w := pulledStateJet q F α x
  let d := Real.sqrt (q.J p)
  let r := m ^ power α
  have hJ₀ := hm.le.trans hmJ
  have hcol : u = StripNorm.column w := Top.entranceWordColumn_at q t d₀ g α x ht hi
  have hgauge (Q₀ : Q →L[ℝ] State) (h : ∀ᶠ y in 𝓝 x, q.e.ℓ (Q₀ (state q (F y))) = 0) :
      q.e.ℓ (Q₀ w) = 0 :=
    (jet_linear hf (q.e.ℓ.comp Q₀) α).symm.trans
      ((jet_congr (g := fun _ => (0:ℝ)) h α).self_of_nhds.trans (jet_zero α))
  have hW (i : Axis) : c.ℓ (u.w i) = 0 := by
    rw [hcol]
    have hside : PressureRows.label (dy i) = 0 := by
      change Cartesian.e (some i.succ) (some 0) = 0
      simp [Cartesian.e]
    exact hgauge (transverseState i) (hv.mono fun _ h => (h.gauge (dy i)).self_of_nhds.trans hside)
  have hp : q.Valid p := hv.self_of_nhds
  have hZ := (scaled_word_Y_Z_test_bounds q F x α N m ε P hm he₀.le he₁ hJ₀ hJ₁ ha hN hc).2
  have hZw : r * (d * ‖c.Z u‖) ≤ 5*P^2*S := by rw [hcol,← mul_assoc]; exact hZ
  have hv' : r * (d * ‖u.v‖) ≤ S := by
    rw [hcol]
    let z := SmallDensity.scaled ε w
    have h : ‖(StripNorm.column w).v‖ ≤ ‖z‖ :=
      (norm_fst_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hm.le _)).trans (pulled_scaled_geometry_and_state q F ε x hm hJ₀ hJ₁ ha hN).2
  have hP := zero_le_one.trans hc.one
  have hr := Real.rpow_nonneg hm.le (power α)
  have hd := Real.sqrt_nonneg (q.J p)
  have hM (v : State) : ‖c.M v‖ ≤ P*‖v‖ :=
    (c.M.le_opNorm v).trans (mul_le_mul_of_nonneg_right hc.M (norm_nonneg _))
  have hRow : ‖c.s u • c.R‖ ≤ P^2*‖c.Z u‖ := by
    rw [c.s_eq u hp.base.residual hW,norm_smul,Real.norm_eq_abs,abs_neg,← Real.norm_eq_abs]
    calc
      _ ≤ ((P/ε)*‖c.Z u‖) * (P*ε) := mul_le_mul
        ((c.ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hc.ell (norm_nonneg _)))
        hc.R (norm_nonneg _) (mul_nonneg (div_nonneg hP he₀.le) (norm_nonneg _))
      _ = _ := by field_simp [he₀.ne'] <;> ring
  have hV : r * (d * ‖c.M u.v + c.s u • c.R‖) ≤ (P+5*P^4)*S := calc
    _ ≤ r * (d * (P*‖u.v‖ + P^2*‖c.Z u‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hM _) hRow)) hd) hr
    _ = P*(r*(d*‖u.v‖)) + P^2*(r*(d*‖c.Z u‖)) := by ring
    _ ≤ P*S + P^2*(5*P^2*S) :=
      add_le_add (mul_le_mul_of_nonneg_left hv' hP) (mul_le_mul_of_nonneg_left hZw (sq_nonneg P))
    _ = _ := by ring
  have hg := Top.entrance_geometry_test_norm q t d₀ g x α N m hm he₀ heq hTest hK
    ha hN ht hJ₁ hv hi hf
  exact geometric_explicit_time_paid c (Top.A q p) a u m (power α) P A G S _ hm hmJ hJ₁
    hP hA (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    hmetric hc.D hg.1 hg.2 hv' hV

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_geometric_time_paid

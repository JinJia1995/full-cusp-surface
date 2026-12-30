import MHDFourCusp.SmallFactorEnergy

/-!
# Leading coefficients of both entrance factors

Write m = μ(start)/ε^51. Its distance from the fixed compression
coefficient k is at most a constant times ε. The divided difference
of the exponential extends continuously to zero. These two facts give
a uniform limit even when the box and the chart vary with ε.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord
open MHD.PressureWord.Top (μ)

variable {ε R ρ L δ κ : ℝ} {q : ℕ} {τ a x : Family → ℝ}
  {U : PlaneRays.Profile} {i : Family}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {E A H M K G Y Z D₁ Λ : ℝ} {n n₀ : ℕ} {B : Box}

namespace SmallFactor

private def divided (i : Family) (J : ℝ → ℝ) (s p : ℝ) (z : ℝ × ℝ) :=
  let R := ShortStrip.price z.2 (fraction i) (J z.1) s
  R * dslope Real.exp 0 (R * z.1 ^ p)

private theorem divided_cont {J : ℝ → ℝ} {s p : ℝ}
    (hJ : ContinuousAt J 0) (hs : s < 1) (hp : 0 < p) :
    ContinuousAt (divided i J s p) (0,i.k) := by
  let R := fun z : ℝ × ℝ => ShortStrip.price z.2 (fraction i) (J z.1) s
  have hc : ContinuousAt R (0,i.k) :=
    ((hJ.comp (x := (0,i.k)) continuousAt_fst).div_const _).mul
      (continuousAt_snd.rpow_const (Or.inr (sub_nonneg.mpr hs.le)))
  have ht : ContinuousAt (fun z : ℝ × ℝ => R z * z.1 ^ p) (0,i.k) :=
    hc.mul (continuousAt_fst.rpow_const (Or.inr hp.le))
  refine hc.mul (ContinuousAt.comp (f := fun z => R z * z.1 ^ p)
    (g := dslope Real.exp 0) ?_ ht)
  simp only [Real.zero_rpow hp.ne',mul_zero]
  exact continuousAt_dslope_same.mpr Real.differentiableAt_exp

private theorem divided_value {J : ℝ → ℝ} {s p m : ℝ} (hs : s < 1)
    (hp : 51*(1-s)-1 = p) (he : 0 < ε) (hm : 0 ≤ m) :
    divided i J s p (ε,m/ε^51) =
      (Real.exp (Time.potential s (J ε) (fraction i * ε) m) - 1) / ε ^ p := by
  let R := ShortStrip.price (m/ε^51) (fraction i) (J ε) s
  have hR : Time.potential s (J ε) (fraction i * ε) m = R * ε ^ p := by
    have hf := fraction_pos i
    have hw := sub_pos.mpr hs
    unfold R Time.potential ShortStrip.price
    rw [Real.div_rpow hm (pow_pos he 51).le, ← Real.rpow_natCast_mul he.le, ← hp,
      Real.rpow_sub he, Real.rpow_one]
    norm_num
    have hr := Real.rpow_pos_of_pos he (51 * (1 - s))
    field_simp
    ring
  rw [hR,eq_div_iff (Real.rpow_pos_of_pos he p).ne']
  change R * dslope Real.exp 0 (R * ε ^ p) * ε ^ p = _
  rw [mul_right_comm]
  simpa only [sub_zero,smul_eq_mul,Real.exp_zero] using
    sub_smul_dslope Real.exp 0 (R * ε ^ p)

private theorem ratio_limit (i : Family) (A : ℝ) {J : ℝ → ℝ} {s p η : ℝ}
    (hJ : ContinuousAt J 0) (hs : s < 1) (hp : 0 < p) (hps : 51*(1-s)-1 = p)
    (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ m : ℝ, 0 ≤ m → |m - i.k*ε^51| ≤ A * ε^52 →
      |(Real.exp (Time.potential s (J ε) (fraction i * ε) m) - 1) / ε ^ p -
        ShortStrip.price i.k (fraction i) (J 0) s| < η := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (divided_cont (i := i) hJ hs hp) η hη
  have ht : ∀ᶠ ε in 𝓝 (0:ℝ), A * ε < δ :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa only [id_eq,mul_zero] using hδ)
  filter_upwards [Ioo_mem_nhdsGT hδ, ht.filter_mono nhdsWithin_le_nhds] with ε he hA
  intro m hm hm'
  have h₀ := pow_pos he.1 51
  have hh : |m/ε^51 - i.k| ≤ A * ε := by
    rw [div_sub' h₀.ne', mul_comm (ε^51) i.k, abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
    exact hm'.trans_eq (by ring)
  have hclose : dist (ε,m/ε^51) (0,i.k) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa only [Real.dist_eq,sub_zero,abs_of_pos he.1] using he.2)
      (by rw [Real.dist_eq]; exact hh.trans_lt hA)
  have hv := hd hclose
  rw [Real.dist_eq,divided_value hs hps he.1 hm] at hv
  simpa only [divided,Real.zero_rpow hp.ne',mul_zero,dslope_same,
    Real.deriv_exp,Real.exp_zero,mul_one] using hv

def hierarchyLeading (i : Family) (G : ℝ) (n : ℕ) :=
  ShortStrip.price i.k (fraction i) (2 + Hierarchy.expense n G) (9/10)

def topLeading (i : Family) :=
  ShortStrip.price i.k (fraction i) 2 (4/5)

/-- The constants on the right are chosen before the solution, the
pressure box and the amplitude. -/
theorem coefficients (i : Family) (ρ L G : ℝ) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {B : Box} {f : PressureRows.Chart} {K : ℝ} {τ : Family → ℝ},
      TubeBounds ε ρ L K i τ B f →
      |(Hierarchy.factor B f n (fraction i * ε) G B.start - 1) / ε ^ ((41:ℝ)/10) -
        hierarchyLeading i G n| < η ∧
      |(squareFactor B f n (fraction i * ε) B.start - 1) / ε ^ ((46:ℝ)/5) -
        topLeading i| < η := by
  have h₁ : ContinuousAt (fun ε => Hierarchy.rate n (fraction i * ε) G) 0 := by
    unfold Hierarchy.rate Top.multiplier
    fun_prop
  have h₂ : ContinuousAt (fun ε => 2 + Top.multiplier n (fraction i * ε)) 0 := by
    unfold Top.multiplier
    fun_prop
  filter_upwards [ratio_limit i (Leading.shift i L ρ) h₁ (by norm_num : (9:ℝ)/10 < 1)
    (by norm_num : (0:ℝ) < 41/10) (by norm_num) hη,
    ratio_limit i (Leading.shift i L ρ) h₂ (by norm_num : (4:ℝ)/5 < 1)
    (by norm_num : (0:ℝ) < 46/5) (by norm_num) hη] with ε h₃ h₄
  intro B f K τ h
  have hm := (h.clock.pos _ (left_mem_Icc.mpr B.time)).le
  simpa only [Hierarchy.factor,squareFactor,hierarchyLeading,topLeading,Hierarchy.rate,
    Top.multiplier,mul_zero,add_zero] using And.intro (h₃ _ hm h.entrance) (h₄ _ hm h.entrance)

end SmallFactor
end MHDFourCusp.Terminal.EntranceCell
end

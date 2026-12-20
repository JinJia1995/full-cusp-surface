import FullCuspRank
import FullCuspCubic

/-!
# The space-time gradient in the cubic scaling

At fixed transverse position the scaled differential converges
uniformly for bounded rescaled displacement. The proof uses the joint
time and label limit with weight J together with the cubic estimate
for J/m. Thus it does not require differentiating an inverse map at
zero spacing.
-/

namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian
open scoped Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : g.Geometry) (h : g.Covered)

theorem label_limit (y : Y 2) :
    Tendsto (G.A h y) (𝓝[<] T h y) (𝓝 ((chart h).center y)) := by
  rw [← G.end_label h y,tendsto_iff_dist_tendsto_zero]
  have last_time : Tendsto (fun t : ℝ => t) (𝓝[<] T h y) (𝓝 (T h y)) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have lim : Tendsto (fun t => (g.C/G.k)*|t-T h y|) (𝓝[<] T h y) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using
      ((last_time.sub_const (T h y)).abs.const_mul (g.C/G.k))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (T h y) g.depth)] with t ht
  rw [Real.dist_eq]
  exact G.A_lip (Ioo_subset_Icc_self ht) (final_mem h y)

theorem mass_limit (y : Y 2) :
    Tendsto (G.mass h y) (𝓝[<] T h y) (𝓝 0) :=
  ((chart h).incoming_J y).comp (tendsto_id.prodMk (G.label_limit h y))

theorem scaled_label_close {C : ℝ} {y : Y 2} {t ζ a L : ℝ}
    (ha : G.ScaledAt h C y t ζ a) (hz : |ζ| ≤ L) :
    dist a ((chart h).center y) ≤
      (C * Real.sqrt (G.mass h y t) + L) * Real.sqrt (G.mass h y t) +
      dist (G.A h y t) ((chart h).center y) := by
  refine (dist_triangle _ (G.A h y t) _).trans (add_le_add ?_ le_rfl)
  have hpos := Real.sqrt_pos.mpr ha.positive
  rw [Real.dist_eq,← div_le_iff₀ hpos]
  have rel := abs_sub_abs_le_abs_sub ((a-G.A h y t)/Real.sqrt (G.mass h y t)) (Z h y ζ)
  have h' := rel.trans ha.near_label
  rw [abs_div,abs_of_pos hpos] at h'
  linarith only [h',(Z_bound h y ζ).trans hz]

/-- Rescaling a vector with a perturbed denominator bounded away from zero. -/
theorem rescale_bound {m J F e : ℝ} {u r : E} (hm : 0 < m) (hf : 1 ≤ F)
    (he : |J/m-F| ≤ e) (small : e ≤ 1/2) :
    ‖m • u - F⁻¹ • r‖ ≤ 2*(‖J • u - r‖ + e * ‖r‖) := by
  have hp : 0 < F := zero_lt_one.trans_le hf
  have lower : 1/2 ≤ J/m := by linarith [(abs_le.mp he).1]
  have eq : (J/m) • (m • u - F⁻¹ • r) =
      J • u - r - ((J/m-F)/F) • r := by
    rw [smul_sub,smul_smul,div_mul_cancel₀ _ hm.ne',smul_smul,sub_div,
      div_self hp.ne',sub_smul,one_smul,div_eq_mul_inv (J/m) F]
    abel
  have upper := norm_sub_le (J • u-r) (((J/m-F)/F) • r)
  rw [← eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < J/m),norm_smul,
    Real.norm_eq_abs,abs_div,abs_of_pos hp] at upper
  have le : |J/m-F|/F ≤ e := (div_le_self (abs_nonneg _) hf).trans he
  linarith only [upper,mul_le_mul_of_nonneg_right lower (norm_nonneg (m • u - F⁻¹ • r)),
    mul_le_mul_of_nonneg_right le (norm_nonneg r)]

def UniformColumn (y : Y 2) (d : Space 2) (r : E) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T h y, ∀ ζ : ℝ, |ζ| ≤ L →
    ‖G.mass h y t • fderiv ℝ (field h) (event t (G.shifted h y t ζ) y) d -
      (factor h y ζ)⁻¹ • r‖ < ε

theorem uniform_column (profile : G.Profile h) {y : Y 2} {d : Space 2} {r : E}
    (lim : Tendsto ((chart h).scaledColumn y d) ((chart h).incoming y) (𝓝 r)) :
    G.UniformColumn h y d r := by
  intro L hL ε hε
  obtain ⟨α,C,hα,_,data⟩ := profile L hL
  have tiny : ∀ᶠ z in (chart h).incoming y, ‖(chart h).scaledColumn y d z - r‖ < ε/4 := by
    simpa only [Metric.mem_ball,dist_eq_norm] using
      lim.eventually (Metric.ball_mem_nhds r (by positivity : (0:ℝ) < ε/4))
  obtain ⟨timeOK,htime,labelOK,hlabel,good⟩ := eventually_prod_iff.mp tiny
  obtain ⟨ρ,hρ,room⟩ := Metric.mem_nhds_iff.mp hlabel
  have hm : Tendsto (fun t => Real.sqrt (G.mass h y t)) (𝓝[<] T h y) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (G.mass_limit h y).sqrt
  have hc := hm.const_mul C
  rw [mul_zero] at hc
  have err := hc.mul_const ‖r‖
  rw [zero_mul] at err
  have close := ((hc.add_const L).mul hm).add
    (tendsto_iff_dist_tendsto_zero.mp (G.label_limit h y))
  rw [mul_zero,zero_add] at close
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (T h y) hα),htime,
    close.eventually_lt_const hρ,hc.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    err.eventually_lt_const (by positivity : (0:ℝ) < ε/4)] with t ht hok hclose hhalf herr
  intro ζ hζ
  obtain ⟨a,ha⟩ := data y t (Ioo_subset_Ico_self ht) ζ hζ
  have aok : labelOK a :=
    room (Metric.mem_ball.mpr ((G.scaled_label_close h ha hζ).trans_lt hclose))
  have ne := good hok aok
  change ‖pos h 1 t y a • fderiv ℝ (field h) (event t (pos h 0 t y a) y) d - r‖ < ε/4 at ne
  rw [ha.position] at ne
  exact (rescale_bound ha.positive (factor_lower h y ζ) ha.spacing hhalf).trans_lt
    (by linarith only [ne,herr])

def RankProfile (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E) : Prop :=
  ∀ y, ∃ (v : ℝ) (K : Y 2),
    let u := state h 0 (T h y) y ((chart h).center y)
    let r := vector h y
    g.ℓ r = 1 ∧
    A u r - (∑ i, K i • D i u r) = v • r ∧
    (∀ d : Space 2, Tendsto ((chart h).scaledColumn y d) ((chart h).incoming y)
      (𝓝 (Chart.conormal v K d • r))) ∧
    ∀ d : Space 2, G.UniformColumn h y d (Chart.conormal v K d • r)

theorem rank_profile {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
    (profile : G.Profile h) (rank : ∀ y, (chart h).ContactRank A D y) :
    G.RankProfile h A D := by
  intro y
  obtain ⟨v,K,normal,characteristic,lim⟩ := rank y
  exact ⟨v,K,normal,characteristic,lim,fun d => G.uniform_column h profile (lim d)⟩

end
end Cusp.FullAtlas.Cuts.Geometry

#print axioms Cusp.FullAtlas.Cuts.Geometry.rank_profile

import FriedrichsCutoffEnergyLimit
import FriedrichsCompactEnergyIntegral
import FriedrichsTruncatedData

namespace Cusp.LocalConstruction
open Set Filter MeasureTheory Strip
open scoped Topology ContDiff

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

noncomputable def energyCutoff (n : ℕ) (x : Cylinder3 p q) : ℝ :=
  dataBump (x.1/(n+1))

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem energyCutoff_continuous (n : ℕ) :
    Continuous (energyCutoff (p := p) (q := q) n) :=
  (show ContDiff ℝ ∞ (⇑dataBump) from dataBump.contDiff).continuous.comp (continuous_fst.div_const _)

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem energyCutoff_eventually_one (x : Cylinder3 p q) :
    ∀ᶠ n in atTop, energyCutoff n x = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_ge (|x.1|)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply dataBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [dataBump,one_mul] using (show |x.1| ≤ (n:ℝ)+1 by
    have h := (Nat.cast_le (α := ℝ)).mpr hn
    linarith)

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem energyCutoff_zero (n : ℕ) (x : Cylinder3 p q)
    (hx : x ∉ Icc (-2*((n:ℝ)+1)) (2*((n:ℝ)+1)) ×ˢ univ) : energyCutoff n x = 0 := by
  have hx' : 2*((n:ℝ)+1) < |x.1| := by
    by_contra hn
    have h := abs_le.mp (le_of_not_gt hn)
    exact hx ⟨⟨by linarith [h.1],h.2⟩,mem_univ _⟩
  apply dataBump.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  apply (le_div_iff₀ (by positivity)).mpr
  exact hx'.le

theorem cylinder_cutoff_energy_hasDerivAt
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (F G : ℝ → Cylinder3 p q → ℝ)
    (hF : ∀ r ∈ I, Continuous (F r))
    (hG : ContinuousOn (fun z : ℝ × Cylinder3 p q => G z.1 z.2) (I ×ˢ univ))
    (hd : ∀ r ∈ I, ∀ x, HasDerivAt (fun a => F a x) (G r x) r) (n : ℕ) :
    Integrable (fun x => energyCutoff n x * G t x) ∧
    HasDerivAt (fun r => ∫ x, energyCutoff n x * F r x)
      (∫ x, energyCutoff n x * G t x) t := by
  apply compact_energy_hasDerivAt hI ht
    (isCompact_Icc.prod isCompact_univ :
      IsCompact (Icc (-2*((n:ℝ)+1)) (2*((n:ℝ)+1)) ×ˢ
        (univ : Set (AddCircle p × AddCircle q))))
  · intro r hr
    exact (energyCutoff_continuous n).mul (hF r hr)
  · exact ((energyCutoff_continuous n).comp continuous_snd).continuousOn.mul hG
  · intro r _ x hx
    rw [energyCutoff_zero n x hx,zero_mul,zero_mul]
    exact ⟨rfl,rfl⟩
  · intro r hr x
    exact (hd r hr x).const_mul _

end Cusp.LocalConstruction

#print axioms Cusp.LocalConstruction.cylinder_cutoff_energy_hasDerivAt

import FixedRestart
import EarlyBackground
import TraceNeighborhood

/-!
# A uniform spatial energy bound for the restart data

Two characteristics bound the nonconstant part of the original profile.
We enlarge this interval to contain the support of the change made by
the cutoff. On each restart slice the new profile and the old one agree
outside the enlarged interval. We differentiate this identity along the
spatial directions, including at the first restart time. In the remaining
compact cylinder we use smoothness of the single field representing all
the restart data.
-/
namespace Cusp.Reg
open Set Filter Frame SimpleWave Strip StripNorm Normal Entry Chain Weights MeasureTheory
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n}

variable [Fintype ι] {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ α d σ : ℝ} {K : Set (Q ι E)}
  {ref : Reference b f w x₀ K} {Z : D → E}

local notation "T₀" => Plane.T w x₀

/-- The radius is independent of the time at which the trace is taken. -/
theorem stationary_tail (wave : Datum b A f w x₀)
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y) :
    ∃ D₁ : ℝ, ∀ s ∈ Ico 0 T₀, ∀ q p, Plane.X w s q = p → D₁ ≤ |p| → f q = f p := by
  obtain ⟨r,flat⟩ := stationary
  have traj (a : ℝ) : Continuous (fun s => Plane.X w s a) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have compact : IsCompact (Icc 0 T₀) := isCompact_Icc
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn
    ((traj r).prodMk (traj (-r))).continuousOn
  refine ⟨max r B,?_⟩
  intro s hs q p root far
  have mono := wave.compression.increasing_before hs.1 hs.2
  have size := hB s ⟨hs.1,hs.2.le⟩
  change ‖(Plane.X w s r,Plane.X w s (-r))‖ ≤ B at size
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at size
  apply flat
  rw [abs_eq_max_neg,le_max_iff] at far
  rcases far with right | left
  · have bound : Plane.X w s r ≤ p :=
      (le_abs_self _).trans (size.1.trans ((le_max_right _ _).trans right))
    exact Or.inl ⟨mono.le_iff_le.mp (bound.trans_eq root.symm),(le_max_left _ _).trans right⟩
  · have bound : -Plane.X w s (-r) ≤ -p :=
      (neg_le_abs _).trans (size.2.trans ((le_max_right _ _).trans left))
    exact Or.inr ⟨mono.le_iff_le.mp (root.trans_le (neg_le_neg_iff.mp bound)),
      by linarith only [show r ≤ -p from (le_max_left _ _).trans left]⟩

variable [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 290000 in
theorem cutoff_energy (ax : Axes e t a y θ l lo up ref.r)
    (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m]
    (wave : Datum b A f w x₀) (ha : 0 < α) (upper : ∀ q, α * deriv w q ≤ 1)
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y)
    (hd : 0 < d) (_hσ : 0 < σ) (size : σ ≤ ref.r) (sZ : ContDiff ℝ ∞ Z)
    (trace : ∀ τ : ℝ, 0 < τ → τ ≤ σ → ∀ x, θ x = T₀-τ →
      modify (restartCut l (ref.track T₀ 0) d) (f x₀)
        (f ∘ preLabel w x₀ α (T₀-τ) θ l) x = Z x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
      Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) Z (f ∘ l)
        (ax.cylinder (T₀-τ) z)) m ∧
      (∫ z, spatialDensity e t (2*sob (n+1)+1) Z (f ∘ l) (ax.cylinder (T₀-τ) z) ∂m) ≤ B := by
  obtain ⟨D₁,tail⟩ := stationary_tail wave stationary
  let c := ref.track T₀ 0
  let r := max D₁ (d+|c|)
  let S := Icc (-r) r ×ˢ (univ : Set (Icc lo up))
  have compact : IsCompact S := isCompact_Icc.prod isCompact_univ
  let g := f ∘ l
  have sg : ContDiff ℝ ∞ g := wave.smooth.comp l.contDiff
  let N := 2*sob (n+1)+1
  let F := fun v z => spatialDensity e t N Z g (ax.cylinder v z)
  have joint : Continuous (Function.uncurry F) :=
    (density_continuous e t N Z g sZ sg).comp ax.cylinder_continuous
  have slab : IsCompact (Icc (T₀-σ) T₀ ×ˢ S) := isCompact_Icc.prod compact
  obtain ⟨C,inner⟩ := slab.exists_bound_of_continuousOn joint.continuousOn
  have control : Integrable (S.indicator (fun _ => max 0 C)) m :=
    (integrable_indicator_iff compact.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr compact.measure_lt_top))
  refine ⟨m.real S * max 0 C,mul_nonneg measureReal_nonneg (le_max_left _ _),?_⟩
  intro τ hτ short
  let s := T₀-τ
  have hs : s ∈ Ico 0 T₀ :=
    ⟨(sub_pos.mpr ((short.trans size).trans_lt ref.time)).le,sub_lt_self _ hτ⟩
  have same (x : D) (hx : θ x = s) (far : l x ∉ Icc (-r) r) : Z x = g x := by
    have gap : r ≤ |l x| := le_of_not_ge (fun h => far (abs_le.mp h))
    have out : d ≤ |l x-c| := by
      have tri := abs_sub_le (l x) c 0
      rw [sub_zero,sub_zero] at tri
      linarith only [tri,show d+|c| ≤ |l x| from (le_max_right _ _).trans gap]
    have root : Plane.X w (θ x) (preLabel w x₀ α s θ l x) = l x :=
      (preLabel_germ θ l wave.compression ha upper hs
        (x := x) (by rw [hx]; exact ⟨hs.1,le_rfl⟩)).eq_of_nhds
    rw [hx] at root
    rw [← trace τ hτ short x hx,modify_one _ _ (restartCut_one hd out)]
    exact tail s hs _ _ root ((le_max_left _ _).trans gap)
  have active : s ∈ Icc (T₀-σ) T₀ := ⟨sub_le_sub_left short _,hs.2.le⟩
  have major (z : ℝ × Icc lo up) : F s z ≤ S.indicator (fun _ => max 0 C) z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have bound : ‖F s z‖ ≤ C := inner (s,z) ⟨active,hz⟩
      rw [Real.norm_eq_abs] at bound
      exact (le_abs_self (F s z)).trans (bound.trans (le_max_right _ _))
    · obtain ⟨time,posn⟩ := ax.cylinder_coord s z
      have far : l (ax.cylinder s z) ∉ Icc (-r) r := by
        rw [posn]
        exact fun h => hz ⟨h,mem_univ _⟩
      rw [indicator_of_not_mem hz]
      unfold F spatialDensity
      refine (Finset.sum_eq_zero ?_).le
      intro β hβ
      have eq := trace_exterior ax sZ sg same β (Cell.mem_spatialWords.mp hβ).2 _ time far
      simp [eq]
  have cont : Continuous (F s) :=
    (density_continuous e t N Z g sZ sg).comp
      (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id))
  have finite : Integrable (F s) m := by
    refine control.mono' cont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (spatialDensity_nonneg e t N Z g (ax.cylinder s z))]
    exact major z
  refine ⟨finite,(integral_mono finite control major).trans ?_⟩
  rw [integral_indicator compact.measurableSet,setIntegral_const,smul_eq_mul]

end Cusp.Reg

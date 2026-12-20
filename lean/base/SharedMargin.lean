import LabelBounds
import CompressionRange
import LowBoundary
import ExteriorLabel
import ReferenceFall

/-!
# Common bounds for the multiplier and the boundary fluxes

All coefficient bounds are selected before the actual solution and
its right endpoint. Only the reference is used past that endpoint.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {r : D → Q ι E} {ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ : ℝ}
variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [Nonempty Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {B : Finset (List κ)} {C radius j P CD B₀ : ℝ}
variable {D₀ width : ℝ} {left right : Set Ω}


omit [Nonempty Ω] in
/-- Only the corrected columns at top order need the fixed lower bound
on the two collars. The flux constant is chosen before the window. -/
theorem UniformTest.shared_collar [FiniteDimensional ℝ E]
    (u : UniformTest b S K M H) (hk : IsCompact K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z) (hj : 0 < j)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (cut : Ω → ℝ) (hcut : Continuous cut) (off : ∀ z, z ∉ left ∪ right → cut z = 0) :
    ∃ D₁ : ℝ, 0 ≤ D₁ ∧
      ∀ {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {q : D → Q ι E} {φ : D → ℝ} {U : D → E}
        {t₁ : ℝ} {η : D → ℝ},
      Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H →
      (∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z) →
      ∀ τ ∈ Icc t₀ t₁, ∀ ε : ℝ, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ z ∂m) +
        (∫ z in right, plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ z ∂m)) ≤ ε ^ 2 →
      ∀ α : List κ, α.length = N →
        (∫ z, cut z * (chartFlux e q r b S α .a (X τ z) +
          chartGeoFlux e q r b S α .a (X τ z)) ∂m) ≤ D₁ * ε ^ 2 := by
  obtain ⟨L,hL₀,hflux⟩ := u.collar_flux hk hs hj e
  obtain ⟨R,hR₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcut.continuousOn
  have hb : 0 ≤ max 0 R * L := mul_nonneg (le_max_left _ _) hL₀
  refine ⟨max 0 R * L, hb, ?_⟩
  intro μ J q φ U t₁ η w hl τ ht ε he α hn
  let p := plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ
  have hp : ∀ z, 0 ≤ p z := fun _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (base_nonneg _ _) (state_nonneg _)
  have hi := Cusp.Spatial.integrable_slice m (hcut.mul (w.normal_flux_continuous ht α))
  have ip : Integrable p m := Cusp.Spatial.integrable_slice m (w.plain_cont τ)
  refine (collar_dominated hb hi ip hp hL hR
    (fun z hz => by rw [off z hz, zero_mul]) ?_).trans ?_
  · intro z hz
    have hjz : j ≤ (q (X τ z)).2.1.1 := by rw [w.spacing τ ht z]; exact hl τ ht z hz
    have hf := hflux q r φ ψ α _ (w.here τ ht z) hjz
    have hc : |cut z| ≤ max 0 R := by
      rw [← Real.norm_eq_abs]
      exact (hR₀ z (mem_univ _)).trans (le_max_right _ _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc]
    refine mul_le_mul hc (hf.trans (mul_le_mul_of_nonneg_left ?_ hL₀))
      (abs_nonneg _) (le_max_left _ _)
    exact Finset.single_le_sum (f := fun β => base (mixed e β (q-r) (X τ z))
      (mixed e β (φ-ψ) (X τ z)) + state (mixed e β (q-r) (X τ z)))
      (fun _ _ => add_nonneg (base_nonneg _ _) (state_nonneg _)) (mem_words.mpr hn.le)
  · have hsum : 0 ≤ (∫ z in left, p z ∂m) + (∫ z in right, p z ∂m) :=
      add_nonneg (integral_nonneg hp) (integral_nonneg hp)
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hsum
      (le_add_of_nonneg_right (one_div_nonneg.mpr hj.le))).trans he) hb

omit [Nonempty Ω] in
/-- The interval of multiplier values is fixed by the metric
comparison. The lower flux is quadratic even at zero spacing. -/
theorem UniformTest.shared_lower_collar [FiniteDimensional ℝ E]
    (u : UniformTest b S K M H) (hk : IsCompact K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (cut : Ω → ℝ) (hcut : Continuous cut) (off : ∀ z, z ∉ left ∪ right → cut z = 0) :
    ∃ D₂ : ℝ, 0 ≤ D₂ ∧
      ∀ {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {q : D → Q ι E} {φ : D → ℝ} {U : D → E}
        {t₁ : ℝ} {η : D → ℝ},
      Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H →
      ∀ τ ∈ Icc t₀ t₁, ∀ ε : ℝ,
      (∫ z in left, plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ z ∂m) +
        (∫ z in right, plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ z ∂m) ≤ ε ^ 2 →
      ∀ α : List κ, α.length ≤ N →
        (∫ z, cut z * (chartLower e q r b S η α .a (X τ z) +
          chartGeoFlux e q r b S α .a (X τ z)) ∂m) ≤ D₂ * ε ^ 2 := by
  obtain ⟨L,hL₀,hflux⟩ := u.lower_collar_flux hk hs (1 / 2) e
  obtain ⟨R,hR₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcut.continuousOn
  have hb : 0 ≤ max 0 R * L := mul_nonneg (le_max_left _ _) hL₀
  refine ⟨max 0 R * L, hb, ?_⟩
  intro μ J q φ U t₁ η w τ ht ε he α hn
  let p := plain N e X (fun _ => q-r) (fun _ => φ-ψ) τ
  have hp : ∀ z, 0 ≤ p z := fun _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (base_nonneg _ _) (state_nonneg _)
  have hi := Cusp.Spatial.integrable_slice m
    (hcut.mul (w.lower_normal_flux_continuous ht α (w.multiplier τ ht)))
  have ip : Integrable p m := Cusp.Spatial.integrable_slice m (w.plain_cont τ)
  refine (collar_dominated hb hi ip hp hL hR (fun z hz => by rw [off z hz, zero_mul])
    ?_).trans (mul_le_mul_of_nonneg_left he hb)
  intro z _
  have hf := hflux q r φ ψ η α _ (w.here τ ht z) (w.multiplier_half τ ht z)
  have hc : |cut z| ≤ max 0 R := by
    rw [← Real.norm_eq_abs]
    exact (hR₀ z (mem_univ _)).trans (le_max_right _ _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_assoc]
  refine mul_le_mul hc (hf.trans (mul_le_mul_of_nonneg_left ?_ hL₀))
    (abs_nonneg _) (le_max_left _ _)
  exact Finset.single_le_sum (f := fun β => base (mixed e β (q-r) (X τ z))
    (mixed e β (φ-ψ) (X τ z)) + state (mixed e β (q-r) (X τ z)))
    (fun _ _ => add_nonneg (base_nonneg _ _) (state_nonneg _)) (mem_words.mpr hn)

/- The actual spacing differs from the reference by at most the
lowest entry of the derivative envelope. -/
omit [BorelSpace Ω] [IsFiniteMeasure m] in
theorem Window.spacing_deviation
    {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {q : D → Q ι E} {φ : D → ℝ} {U : D → E}
    {t₁ τ ρ : ℝ}
    (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
    (ht : τ ∈ Icc t₀ t₁)
    (henv : envelope d e (join (q-r) (φ-ψ)) X τ ≤ ρ) (z : Ω) :
    |J τ z - (r (X τ z)).2.1.1| ≤ ρ := by
  have hn : ([] : List κ).length < 7 * sob d := by simp only [List.length_nil,sob]; omega
  have hq : ‖q (X τ z) - r (X τ z)‖ ≤ ρ :=
    (norm_fst_le _).trans (w.slab.low_iff.mp henv [] hn z)
  let v := q (X τ z) - r (X τ z)
  have hd : |(q (X τ z)).2.1.1 - (r (X τ z)).2.1.1| ≤ ρ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans hq))
  rwa [w.spacing τ ht z] at hd

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure m] in
/-- If the reference spacing at a contact label has fallen by at most ρ
below zero, the delay costs at most ρ/c. The rate bound at every label
then controls the loss of exterior spacing on the same interval. -/
theorem reference_delay {c Tmax tstar : ℝ} (hc : 0 < c)
    (hX : Continuous (Function.uncurry X)) (href : ContDiff ℝ ∞ r)
    (velocity : ∀ s ∈ Icc t₀ Tmax, ∀ z, HasDerivAt (fun τ => X τ z) (e t) s)
    (hplane : ∀ s ∈ Icc t₀ Tmax, ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50)
    (hstar : tstar ∈ Icc t₀ Tmax) (z₀ : Ω) (hzero : (r (X tstar z₀)).2.1.1 = 0) :
    ∀ τ ∈ Icc t₀ Tmax, ∀ ρ : ℝ, 0 ≤ ρ → -ρ ≤ (r (X τ z₀)).2.1.1 →
      c * (τ-tstar) ≤ ρ ∧
      (τ ≤ tstar → ∀ z, c * (tstar-τ) ≤ (r (X τ z)).2.1.1 - (r (X tstar z)).2.1.1) ∧
      ∀ z, (r (X tstar z)).2.1.1 - (r (X τ z)).2.1.1 ≤ 2*ρ := by
  let Jref := fun s z => (r (X s z)).2.1.1
  have compare (u v : ℝ) (hu : u ∈ Icc t₀ Tmax) (hv : v ∈ Icc t₀ Tmax)
      (huv : u ≤ v) (z : Ω) :
      Jref v z + c * (v-u) ≤ Jref u z ∧
      Jref u z ≤ Jref v z + ((1+1/20)*c) * (v-u) := by
    rcases huv.eq_or_lt with he | hlt
    · simp [he]
    have hcomp : Formation.Compression Jref u v c ((1+1/20)*c) := by
      refine ⟨hlt,hc,by linarith only [hc],?_,?_⟩
      · intro x
        have hx : Continuous (fun s => X s x) :=
          hX.comp (continuous_id.prodMk (continuous_const (y := x)))
        exact (href.continuous.comp hx).snd.fst.fst.continuousOn
      · intro x s hs
        have hs' : s ∈ Icc t₀ Tmax := ⟨hu.1.trans hs.1,hs.2.le.trans hv.2⟩
        have hd : HasDerivAt (fun τ => r (X τ x)) (mixed e [t] r (X s x)) s :=
          ((contDiff_infty_iff_fderiv.mp href).1 _).hasFDerivAt.comp_hasDerivAt s
            (velocity s hs' x)
        have hr : HasDerivAt (fun τ => Jref τ x) (mixed e [t] r (X s x)).2.1.1 s :=
          (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).hasFDerivAt.comp_hasDerivAt s
            ((G ι E).hasFDerivAt.comp_hasDerivAt s hd)
        obtain ⟨hlo,hhi⟩ := hplane s hs' x
        exact ⟨_,hr.hasDerivWithinAt,by linarith only [hlo,hc],by linarith only [hhi,hc]⟩
    exact Formation.spacing_at hcomp z
  intro τ hτ ρ hρ hcontact
  change -ρ ≤ Jref τ z₀ at hcontact
  change Jref tstar z₀ = 0 at hzero
  have early (hle : τ ≤ tstar) (z : Ω) :
      c * (tstar-τ) ≤ Jref τ z - Jref tstar z := by
    linarith only [(compare τ tstar hτ hstar hle z).1]
  rcases le_total τ tstar with hle | hle
  · refine ⟨(mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hle)).trans hρ,early,?_⟩
    intro z
    change Jref tstar z - Jref τ z ≤ 2*ρ
    linarith only [hρ,early hle z,mul_nonneg hc.le (sub_nonneg.mpr hle)]
  · have delay : c * (τ-tstar) ≤ ρ := by
      linarith only [hcontact,hzero,(compare tstar τ hstar hτ hle z₀).1]
    refine ⟨delay,early,?_⟩
    intro z
    change Jref tstar z - Jref τ z ≤ 2*ρ
    linarith only [hρ,delay,(compare tstar τ hstar hτ hle z).2]

variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E} {Tmax c : ℝ}

omit [BorelSpace Ω] [IsFiniteMeasure m] in
set_option maxHeartbeats 2600000 in
/-- Choose the common coefficient bound and the perturbation radius
before the actual graph, its interval, the multiplier and the costs.
Only the reference and its first two derivatives enter the choice. -/
theorem UniformTest.shared_center (u : UniformTest b S K M H)
    (p : NormalRows.Region b K W) (radius : ℝ) (hc : 0 < c)
    (hX : Continuous (Function.uncurry X)) (hr : ContDiff ℝ ∞ r)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (inside : ∀ s ∈ Icc t₀ Tmax, ∀ z, r (X s z) ∈ interior K)
    (lift : ∀ v ∈ interior K, MetricLift b S f v)
    (hy : ∀ i, y i ≠ t) (hj : 0 < j) (hw : 0 < width) :
    ∃ L r₀ : ℝ, 0 ≤ L ∧ 0 < r₀ ∧
    ∀ {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {q : D → Q ι E} {φ : D → ℝ} {U : D → E} {t₁ : ℝ},
      Window m μ J d N e t a y X q r φ ψ b S (fun _ => 0) χ l U A U₀ B C t₀ t₁ K M H →
      t₁ ≤ Tmax →
      (∀ s ∈ Icc t₀ t₁, ∀ z, (b.model (r (X s z))).L (b.coeff (r (X s z))).R ≤ -c) →
      (∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
        ∀ s ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
          (X τ z + s • e i) (X τ z')) →
      ∀ τ ∈ Icc t₀ t₁,
      envelope d e (join (q-r) (φ-ψ)) X τ ≤ min radius r₀ →
      stripSize m μ J d N e t X (q-r) (φ-ψ) τ ≤ 1 →
      ∀ {R ε : ℝ} (k : Costs d N c R ε (testedCost M H))
        {π : D →L[ℝ] ℝ} {a₀ : ℝ} {lab : Ω → ℝ} {η : D → ℝ},
        k.c₀ = c/2 → LabelWeight e t a π a₀ k.ν k.δ η →
        (∀ z, π (X τ z) - a₀ = lab z) →
        (∀ z, |lab z| ≤ k.δ → χ z = 1) →
        (∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) →
        LowerConditions {z | |lab z| ≤ k.δ} d N e t a y X q r φ b S η χ l U A U₀ f k L τ := by
  obtain ⟨B₂,ref₂⟩ := compact_word_bound e 2 hX
    (t₀ := t₀) (t₁ := Tmax) (f := r) (fun _ _ _ => hr.contDiffAt)
  let Rj := max ((radius+B₂) / Real.sqrt j) (1/width + (radius+B₂)*width)
  obtain ⟨P₁,hP,hd⟩ := drift_range e t a y p.compact u.regular (radius+B₂) Rj
  obtain ⟨P₂,_,hm⟩ := matrix_range e p.compact u.regular hs (radius+B₂)
  obtain ⟨r₁,h₁,hcomp⟩ := compression_radius p (half_pos hc)
  have hcont : Continuous (fun v : Q ι E × (ℝ × Ω) => v.1 + r (X v.2.1 v.2.2)) :=
    continuous_fst.add (hr.continuous.comp (hX.comp continuous_snd))
  have he : ∀ᶠ v in 𝓝 (0 : Q ι E), ∀ z ∈ Icc t₀ Tmax ×ˢ (univ : Set Ω),
      v + r (X z.1 z.2) ∈ interior K := by
    apply (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
    intro z hz
    refine (hcont.tendsto (0,z)).eventually (isOpen_interior.mem_nhds ?_)
    simpa only [zero_add] using inside z.1 hz.1 z.2
  obtain ⟨r₂,h₂,hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨max P₁ P₂,min r₁ r₂,hP.trans (le_max_left _ _),lt_min h₁ h₂,?_⟩
  intro μ J q φ U t₁ w hend hplane seg τ ht hz _hf R ε k π a₀ lab η hc₀ hη hxy hχ hp
  have htMax : τ ∈ Icc t₀ Tmax := ⟨ht.1,ht.2.trans hend⟩
  obtain ⟨henv,hsmall⟩ := le_min_iff.mp hz
  have hn : ([] : List κ).length < 7 * sob d := by simp only [List.length_nil,sob]; omega
  have hdist (z : Ω) : ‖q (X τ z) - r (X τ z)‖ ≤ min r₁ r₂ :=
    (norm_fst_le _).trans (w.slab.low_iff.mp hsmall [] hn z)
  have hin (z : Ω) : q (X τ z) ∈ interior K := by
    have hmem : q (X τ z) - r (X τ z) ∈ Metric.closedBall (0 : Q ι E) r₂ := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (hdist z).trans (min_le_right _ _)
    simpa only [sub_add_cancel] using hball hmem (τ,z) ⟨htMax,mem_univ _⟩
  have hq₁ := w.first_size (B₀ := B₂) henv (fun z i => ref₂ [i] (by simp) τ htMax z)
  have g := hη.setup (X := X) (τ := τ) (q := q) (b := b) (S := S) (f := f)
    (fun z => lift _ (hin z)) hxy hχ
  refine ⟨hp,g,?_,?_,?_⟩
  · intro z
    rw [hc₀]
    exact hcomp _ (w.here τ ht z) _ (interior_subset (inside τ htMax z))
      ((hdist z).trans (min_le_left _ _)) (by
        rw [show 2*(c/2) = c by ring]
        exact hplane τ ht z)
  · intro z
    refine hd q r w.graph _ (w.here τ ht z) (hq₁ z) ?_ _ (le_max_left _ _)
    intro i
    rw [Normal.Symbols.coeff_J,w.spacing τ ht z]
    exact w.spacing_line ht henv (fun α ha => ref₂ α ha τ htMax) hj hw (y i) z
      (fun hj' => seg τ ht z hj' (y i) (hy i))
  · intro z
    have hx := w.here τ ht z
    have hb := hm q w.graph _ hx (hq₁ z)
    exact hb.jet (ν := k.ν) (δ := k.δ) (hp z) (g.lift z) (g.regular z) (fun v => (u.form _ hx v).reverse)
      rfl (hη.scaled _) (hη.slope _) (le_max_right _ _)

end
end Cusp.StripNorm

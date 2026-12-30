import MHDFourCusp.LabelTaylor

/-!
# Label derivatives of the three entry traces for one MHD datum

The Taylor argument is carried out on the divided traces J, v/ε and
Jₜ/ε. These are all regular at zero. Their values and first variations
there follow from the fixed-time equations. The only extra regularity
over `Regional.FixedTime` is two more derivatives at the entry section.
-/

set_option autoImplicit false
namespace MHDFourCusp.LabelPropagation
open Set Filter Topology MHD MHD.PlaneEquations Mixed
open MHD.Linearized MHD.Linearized.Scaled
open Regional (FixedTime earlyField earlyChart)
open PlaneRays (Background Entrance X α)
open PlaneFlow (Below)
open Interaction (graph spacing)
open scoped ContDiff
noncomputable section

variable {K : Set State} {F : ℝ → Field} {i : Family} {k : ℕ}
variable {ε a τ A δ L T₀ : ℝ}

/-- Joint regularity of the normalized field and its charts at the
entry slice. Both are taken on the same short-time solution. -/
structure Regular (F : ℝ → Field) (τ : ℝ) : Prop where
  field : ∀ x, ContDiffAt ℝ 5 (Function.uncurry F) (0,τ,x)
  chart : ∀ i a, ContDiffAt ℝ 5 (Function.uncurry (earlyChart F i)) (0,τ,a)

def traceJ (F : ℝ → Field) (i : Family) (τ : ℝ) (p : Point) :=
  Scaled.J (earlyChart F i) p.2 (p.1,τ)
def traceV (F : ℝ → Field) (i : Family) (τ : ℝ) (p : Point) :=
  Scaled.V F (earlyChart F i) p.2 i (p.1,τ)
def traceRate (F : ℝ → Field) (i : Family) (τ : ℝ) (p : Point) :=
  Slab.rateJ F (earlyChart F i) p.2 i (p.1,τ)

private theorem partial_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ → Point → E} {y : ℝ × Point}
    (h : ContDiffAt ℝ 5 (Function.uncurry U) y) :
    ContDiffAt ℝ 4 (fun w : ℝ × Point => fderiv ℝ (U w.1) w.2 (0,1)) y := by
  have hc : ContDiffAt ℝ 4
      (fun w => fderiv ℝ (Function.uncurry U) w (0,0,1)) y :=
    (h.fderiv_right (by decide)).clm_apply contDiffAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [h.eventually (by decide)] with w hw
  have hd := (hw.differentiableAt (by decide)).hasFDerivAt.comp (f := fun z => (w.1,z)) w.2
    ((hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2))
  exact DFunLike.congr_fun hd.fderiv (0,1)

theorem Regular.traces (h : Regular F τ) (i : Family) (a : ℝ) :
    ContDiffAt ℝ 4 (traceJ F i τ) (0,a) ∧
    ContDiffAt ℝ 4 (traceV F i τ) (0,a) ∧
    ContDiffAt ℝ 4 (traceRate F i τ) (0,a) := by
  let Y := earlyChart F i
  let G := fun p : Point => graph (Y p.1) (τ,p.2)
  let R := fun p : Point => Scaled.physical p.1 (F p.1 (G p))
  let M := fun j (p : Point) => mode p.1 (F p.1) j (G p)
  have hq : ContDiffAt ℝ 4 (fun p : Point => (p.1,τ,p.2)) (0,a) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  have hy := (h.chart i a).of_le (by decide : (4:WithTop ℕ∞) ≤ 5)
  have hg : ContDiffAt ℝ 4 G (0,a) := contDiffAt_const.prodMk
    (hy.comp (f := fun p : Point => (p.1,τ,p.2)) (0,a) hq)
  have hj : ContDiffAt ℝ 4 (traceJ F i τ) (0,a) := (partial_four (h.chart i a)).comp
    (f := fun p : Point => (p.1,τ,p.2)) (0,a) hq
  have hu := h.field (G (0,a)).2
  have hp : ContDiffAt ℝ 4 (fun p => (p.1,G p)) (0,a) := contDiffAt_fst.prodMk hg
  have huc := (hu.of_le (by decide : (4 : WithTop ℕ∞) ≤ 5)).comp
    (f := fun p => (p.1,G p)) (0,a) hp
  have hr : ContDiffAt ℝ 4 R (0,a) := contDiffAt_const.add (contDiffAt_fst.smul huc)
  have ho : R (0,a) ∈ oblique := by simpa [R, Scaled.physical] using rest_oblique
  have hm (j) : ContDiffAt ℝ 4 (M j) (0,a) := by
    have hw := ((magnetosonicRow_smooth j ho).of_le (by decide : (4 : WithTop ℕ∞) ≤ ∞)).comp
      (0,a) hr
    have hdp := (partial_four hu).comp (f := fun p => (p.1,G p)) (0,a) hp
    exact hw.clm_apply hdp
  have hd : ContDiffAt ℝ 4 (fun p => ∑ j, speedDerivative i (R p) j * M j p) (0,a) := by
    refine ContDiffAt.sum fun j _ => ?_
    exact (((PlaneEquations.speedDerivative_smooth i j ho).of_le (by decide)).comp _ hr).mul (hm j)
  exact ⟨hj,hj.mul (hm i),hj.mul hd⟩

private theorem chart_regular (h : Background (fun _ => T₀) (earlyField F ε) 1 univ)
    (ht : τ ∈ Ico 0 T₀) (i : Family) (a : ℝ) :
    ContDiffAt ℝ 2 (spacing (earlyChart F i ε)) (τ,a) ∧
    ContDiffAt ℝ 2 (amplitude i (earlyField F ε) (earlyChart F i ε)) (τ,a) ∧
    ContDiffAt ℝ 2 (time (spacing (earlyChart F i ε))) (τ,a) := by
  let Y := earlyChart F i ε
  have hx : ContDiffAt ℝ ∞ Y (τ,a) := (h.forward i ht.1 (fun _ => ht.2) a).2.smooth
  have hz : Below (fun _ => T₀) (graph Y (τ,a)) := ht
  have hu := (h.smooth _ hz).self_of_nhds
  have hs := (h.physical _ hz).admissible
  have hj : ContDiffAt ℝ ∞ (spacing Y) (τ,a) := direction_regular hx _ (by simp)
  have hd := (hu.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : Point)))
  have hv : ContDiffAt ℝ ∞ (amplitude i (earlyField F ε) Y) (τ,a) :=
    hj.mul ((((magnetosonicRow_smooth i hs).comp _ hu).clm_apply hd).comp _
      (contDiffAt_fst.prodMk hx))
  exact ⟨hj.of_le (by decide), hv.of_le (by decide), direction_regular hj _ (by decide)⟩

private theorem chart_rows (h : FixedTime F T₀) (ht : τ ∈ Ioo 0 T₀)
    (i : Family) (hk : 1 ≤ k) (h₂ : k ≤ 2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a,
      label k (spacing (earlyChart F i ε)) (τ,a) = row k (traceJ F i τ) (ε,a) ∧
      label k (amplitude i (earlyField F ε) (earlyChart F i ε)) (τ,a) =
        ε * row k (traceV F i τ) (ε,a) ∧
      label k (time (spacing (earlyChart F i ε))) (τ,a) =
        ε * row k (traceRate F i τ) (ε,a) := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h.slab i).system,
    eventually_nhdsWithin_of_eventually_nhds h.solution] with ε he hf a
  obtain ⟨hj,hv,hr⟩ := chart_regular hf.1 ⟨ht.1.le,ht.2⟩ i a
  refine ⟨(row_label hj hk h₂).symm,
    row_scale (b := fun y => traceV F i τ (ε,y)) hv hk h₂ ?_,
    row_scale (b := fun y => traceRate F i τ (ε,y)) hr hk h₂ ?_⟩
  · intro y
    have hu := (he (graph (earlyChart F i ε) (τ,y)) ht).1
    rw [amplitude,Regional.earlyField,mode_scale hu.diff]
    change _ = ε * (spacing (earlyChart F i ε) (τ,y) *
      mode ε (F ε) i (graph (earlyChart F i ε) (τ,y)))
    ring
  · intro y
    exact (he (graph (earlyChart F i ε) (τ,y)) ht).1.spacing_eq (he (τ,y) ht).2

private theorem dk_const (hk : 1 ≤ k) (h₂ : k ≤ 2) :
    dk k (fun _ => (1:ℝ)) = fun _ => 0 := by
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact deriv_const' _
  · change deriv (deriv (fun _ : ℝ => (1:ℝ))) = _
    rw [deriv_const',deriv_const']

private theorem dk_linear {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hk : 1 ≤ k) (h₂ : k ≤ 2) (c : ℝ) :
    dk k (fun y => c * f y + g y) = fun y => c * dk k f y + dk k g y := by
  have h (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
      deriv (fun y => c*u y + v y) = fun y => c*deriv u y + deriv v y := by
    funext y
    rw [deriv_add ((differentiableAt_const c).mul (hu.differentiable (by simp) y))
      (hv.differentiable (by simp) y),deriv_const_mul_field]
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact h _ _ hf hg
  · change deriv (deriv (fun y => c * f y + g y)) = _
    rw [h _ _ hf hg]
    exact h _ _ (contDiff_infty_iff_deriv.mp hf).2 (contDiff_infty_iff_deriv.mp hg).2

private theorem cubic {x b d C : ℝ} (he : 0 ≤ ε)
    (h : |x - (b + ε * d)| ≤ C * ε^2) :
    |ε * x - (ε * b + ε^2 * d)| ≤ C * ε^3 := by
  rw [show ε * x - (ε * b + ε^2 * d) = ε * (x - (b + ε * d)) by ring,
    abs_mul, abs_of_nonneg he]
  exact (mul_le_mul_of_nonneg_left h he).trans_eq (by ring)

private theorem smoothP (i : Family) : ContDiff ℝ ∞ (timingData i).P :=
  contDiff_const.mul (contDiff_infty_iff_deriv.mp (projected_smooth i)).2

private theorem continuous_Q (i : Family) (hk : 1 ≤ k) (h₂ : k ≤ 2) :
    Continuous (dk k (timingData i).Q) := by
  have h := (contDiff_infty_iff_deriv.mp (Q_smooth i)).2
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact h.continuous
  · exact (contDiff_infty_iff_deriv.mp h).2.continuous

def Order (k : ℕ) (i : Family) (U : Field) (x : Scalar) (a t ε C : ℝ) : Prop :=
  |label k (amplitude i U x) (t,a) -
    (ε * dk k (deriv (projected i)) a + ε^2 * dk k (V₂ i) a)| ≤ C * ε^3 ∧
  |label k (time (spacing x)) (t,a) -
    (ε * dk k (timingData i).P a + ε^2 * dk k (timingData i).Q a)| ≤ C * ε^3 ∧
  |label k (spacing x) (t,a) - (ε*t * dk k (timingData i).P a +
    ε * dk k (timingData i).B a + ε^2*t * dk k (timingData i).Q a)| ≤ C * ε^2

theorem Order.mono {U : Field} {x : Scalar} {C D : ℝ} (h : Order k i U x a τ ε C)
    (he : 0 ≤ ε) (hc : C ≤ D) : Order k i U x a τ ε D :=
  ⟨h.1.trans (by gcongr),h.2.1.trans (by gcongr),h.2.2.trans (by gcongr)⟩

private theorem entry_order (h : FixedTime F T₀) (hr : Regular F τ)
    (ha : 0 < A) (hsep : A+9 ≤ τ) (ht : τ < T₀)
    (i : Family) (hk : 1 ≤ k) (h₂ : k ≤ 2) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a, |a| ≤ A →
      Order k i (earlyField F ε) (earlyChart F i ε) a τ ε C := by
  let S := Icc (-A) A
  have hc : IsCompact S := isCompact_Icc
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by linarith)
  have hτ : τ ∈ Ioo 0 T₀ := ⟨by linarith,ht⟩
  have hτ' : τ ∈ Ico 0 T₀ := ⟨hτ.1.le,ht⟩
  have h₉ (a) (hy : a ∈ S) : |a|+9 ≤ τ := (add_le_add_right (abs_le.mpr hy) 9).trans hsep
  have h₁ (a) (hy : a ∈ S) : |a|+1 ≤ τ := by linarith [h₉ a hy]
  have h₀ (a) : traceV F i τ (0,a) = deriv (projected i) a := by
    change Scaled.J (earlyChart F i) a (0,τ) * Scaled.W F (earlyChart F i) a i (0,τ) = _
    rw [(h.slab i).zero_J hτ' a, (h.slab i).zero_W hτ, wave_ray]
    simp
  have hm := h.slab i
  have hd : ContDiff ℝ ∞ (fun y => τ * (timingData i).P y + B i y) :=
    (contDiff_const.mul (smoothP i)).add (B_smooth i)
  have hd₀ (a) (hy : a ∈ S) := hm.entry_coefficients ht (by linarith) (h₁ a hy)
  obtain ⟨C,hC,hJ⟩ := taylor hc hs (f := traceJ F i τ)
    (fun y _ => (hr.traces i y).1) (contDiff_const (c := (1:ℝ))) hd
    (fun y _ => hm.zero_J hτ' y) (fun y hy => (hd₀ y hy).1) hk h₂
  obtain ⟨D,hD,hV⟩ := taylor hc hs (f := traceV F i τ)
    (fun y _ => (hr.traces i y).2.1) (contDiff_infty_iff_deriv.mp (projected_smooth i)).2
    (V₂_smooth i) (fun y _ => h₀ y) (fun y hy => (hd₀ y hy).2) hk h₂
  obtain ⟨E,hE,hR⟩ := taylor hc hs (f := traceRate F i τ)
    (fun y _ => (hr.traces i y).2.2) (smoothP i) (Q_smooth i)
    (fun y hy => hm.rateJ_zero hτ (h₁ y hy))
    (fun y hy => Slab.rateJ_coefficient h.slab i ht (h₉ y hy)) hk h₂
  obtain ⟨B₀,hB⟩ := hc.exists_bound_of_continuousOn (continuous_Q i hk h₂).continuousOn
  let H := C + |τ| * |B₀| + D + E
  have hb : 0 ≤ |τ| * |B₀| := by positivity
  refine ⟨H,by unfold H; positivity,?_⟩
  filter_upwards [hJ,hV,hR,chart_rows h hτ i hk h₂,self_mem_nhdsWithin]
    with ε hJ₁ hV₁ hR₁ hw he a hay
  have hy : a ∈ S := abs_le.mp hay
  have he' : 0 ≤ ε := le_of_lt he
  have hv := cubic he' (hV₁ a hy)
  have hz := cubic he' (hR₁ a hy)
  have hj := hJ₁ a hy
  rw [dk_const hk h₂,dk_linear (smoothP i) (B_smooth i) hk h₂,zero_add] at hj
  unfold Order
  rw [(hw a).1,(hw a).2.1,(hw a).2.2]
  refine ⟨hv.trans (mul_le_mul_of_nonneg_right (show D ≤ H by unfold H; linarith)
    (pow_nonneg he' _)),hz.trans (mul_le_mul_of_nonneg_right (show E ≤ H by unfold H; linarith)
    (pow_nonneg he' _)),?_⟩
  have hq := (hB a hy).trans (le_abs_self B₀)
  rw [Real.norm_eq_abs] at hq
  have hh : |ε^2*τ * dk k (timingData i).Q a| ≤ |τ| * |B₀| *ε^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ε^2*|τ|)).trans_eq (by ring)
  rw [← sub_sub, show ε*τ * dk k (timingData i).P a + ε * dk k (timingData i).B a =
    ε * (τ * dk k (timingData i).P a + dk k (B i) a) by
      change ε*τ * dk k (timingData i).P a + ε * dk k (B i) a = _
      ring]
  refine (abs_sub _ _).trans ((add_le_add hj hh).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold H; linarith) (sq_nonneg _)

/-- All four profiles use one solution of the fixed-time Cauchy problem. -/
theorem entry (h : FixedTime F T₀) (hr : Regular F τ)
    (ha : 0 < A) (hsep : A+9 ≤ τ) (ht : τ < T₀) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i a, |a| ≤ A →
      Jet i (earlyField F ε) (earlyChart F i ε) a τ ε C := by
  choose c hc hb using fun i => entry_order h hr ha hsep ht i (k := 1) le_rfl (by decide)
  choose d hd he using fun i => entry_order h hr ha hsep ht i (k := 2) (by decide) le_rfl
  let C := ∑ i, (c i + d i)
  have h₀ i : 0 ≤ c i + d i := add_nonneg (hc i).le (hd i).le
  have hm i : c i + d i ≤ C :=
    Finset.single_le_sum (fun j _ => h₀ j) (Finset.mem_univ i)
  refine ⟨C,(add_pos (hc Family.rightFast) (hd _)).trans_le (hm _),?_⟩
  filter_upwards [eventually_all.mpr hb,eventually_all.mpr he,self_mem_nhdsWithin]
    with ε h₁ h₂ hε i a hay
  have hu (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
      Order k i (earlyField F ε) (earlyChart F i ε) a τ ε C := by
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact (h₁ i a hay).mono (le_of_lt hε) ((le_add_of_nonneg_right (hd i).le).trans (hm i))
    · exact (h₂ i a hay).mono (le_of_lt hε) ((le_add_of_nonneg_left (hc i).le).trans (hm i))
  exact ⟨fun k hk hk' => (hu k hk hk').1,fun k hk hk' => (hu k hk hk').2.1,
    fun k hk hk' => (hu k hk hk').2.2⟩

/-- Uniform derivative expansions on every regular truncation, using
the actual datum and the computed interaction coefficients. -/
theorem all_rays (h : FixedTime F T₀) (hr : Regular F τ)
    (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : Entry.radius δ 3 < A) (hl : 0 ≤ L)
    (hsep : A + 9 ≤ τ) (ht : τ < T₀) :
    ∃ D > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Background T U 1 K →
      Entry.Datum T U ε → ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
        ∀ i, |α U i z| ≤ A → ∀ y ∈ Icc τ z.1, Jet i U (X U i) (α U i z) y ε D := by
  obtain ⟨C,hC,he⟩ := entry h hr e.width hsep ht
  exact regional h hc ho e ha hl ht hC.le he

end
end MHDFourCusp.LabelPropagation

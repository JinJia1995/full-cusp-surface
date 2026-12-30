import MHDFourCusp.SmallChange

/-!
# The top flux defect in physical units

The label derivative of J can be of order one. In the normal flux it
occurs in the derivative of Jσ, so its multiplier is small. In the other
fluxes J is differentiated only in time or in a transverse direction.
This gives a bound for each of the four differentiated matrices before
testing against a column. No uniform positive lower bound for J is needed.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallDefect
open Cusp Top
open PressureRows (Chart Eigen)
open PressureEnergy (Dir line partialD along_line)
open scoped ContDiff

/-- Bounds for a coefficient and its derivative on one coordinate line. -/
private structure Along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) : Prop where
  diff : DifferentiableAt ℝ f 0
  value : ‖f 0‖ ≤ a
  slope : ‖deriv f 0‖ ≤ b

namespace Along
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b r s : ℝ} {f g : ℝ → E}

private theorem of_partial {φ : Point → E} {x : Point} {j : Dir}
    (hf : ContDiffAt ℝ 1 φ x) (ha : ‖φ x‖ ≤ a) (hb : ‖partialD j φ x‖ ≤ b) :
    Along (fun t => φ (line x j t)) a b :=
  ⟨along_line (hf.differentiableAt le_rfl) j,by simpa using ha,hb⟩

private theorem weaken (h : Along f a b) (ha : a ≤ r) (hb : b ≤ s) : Along f r s :=
  ⟨h.diff,h.value.trans ha,h.slope.trans hb⟩

private theorem add (h : Along f a b) (k : Along g r s) :
    Along (fun t => f t + g t) (a + r) (b + s) := by
  have hd := h.diff.hasDerivAt.add k.diff.hasDerivAt
  refine ⟨hd.differentiableAt,(norm_add_le _ _).trans (add_le_add h.value k.value),?_⟩
  rw [hd.deriv]
  exact (norm_add_le _ _).trans (add_le_add h.slope k.slope)

private theorem smul {u : ℝ → ℝ} (h : Along u a b) (k : Along f r s) :
    Along (fun t => u t • f t) (a * r) (a * s + b * r) := by
  have hd := h.diff.hasDerivAt.smul k.diff.hasDerivAt
  have ha := (norm_nonneg _).trans h.value
  have hb := (norm_nonneg _).trans h.slope
  refine ⟨hd.differentiableAt,?_,?_⟩
  · exact (norm_smul_le _ _).trans (mul_le_mul h.value k.value (norm_nonneg _) ha)
  · rw [hd.deriv]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_smul_le _ _).trans (mul_le_mul h.value k.slope (norm_nonneg _) ha))
      ((norm_smul_le _ _).trans (mul_le_mul h.slope k.value (norm_nonneg _) hb)))

private theorem linear (h : Along f a b) (T : E →L[ℝ] F) :
    Along (fun t => T (f t)) (‖T‖ * a) (‖T‖ * b) := by
  have hd := (T.hasFDerivAt (x := f 0)).comp_hasDerivAt 0 h.diff.hasDerivAt
  refine ⟨hd.differentiableAt,
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h.value (norm_nonneg _)),?_⟩
  rw [show deriv (fun t => T (f t)) 0 = _ from hd.deriv]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h.slope (norm_nonneg _))

private theorem comp {u : ℝ → F →L[ℝ] G} {v : ℝ → E →L[ℝ] F}
    (h : Along u a b) (k : Along v r s) :
    Along (fun t => (u t).comp (v t)) (a * r) (b * r + a * s) := by
  have hd := h.diff.hasDerivAt.clm_comp k.diff.hasDerivAt
  have ha := (norm_nonneg _).trans h.value
  have hb := (norm_nonneg _).trans h.slope
  refine ⟨hd.differentiableAt,?_,?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul h.value k.value (norm_nonneg _) ha)
  · rw [hd.deriv]
    exact (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h.slope k.value (norm_nonneg _) hb))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h.value k.slope (norm_nonneg _) ha)))

end Along

variable {q : Chart} {x : Point} {ε P D : ℝ}

/-- Every matrix multiplying a first derivative is bounded. Its
derivative in that same direction gains a factor of ε. -/
private theorem principal (h : Smooth q x) (g : SmallChange.Bounds q x ε P)
    (hj : q.J x ≤ 1) (he : 0 < ε) (hu : ε ≤ 1) (j : Dir) :
    Along (fun t => ColumnFlux.principal (c q (line x j t)) j)
      (P + P) ((P + P*P + P) * ε) := by
  have hp := zero_le_one.trans g.one
  have hi : Along (fun _ => ContinuousLinearMap.id ℝ State) 1 0 :=
    ⟨differentiableAt_const _,ContinuousLinearMap.norm_id_le,
      by simp⟩
  have hj' : ‖q.J x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos h.valid.positive]
    exact hj
  have hJ (i : Dir) (hi : i ≠ .a) : Along (fun t => q.J (line x i t)) 1 (P*ε) :=
    Along.of_partial (φ := q.J) (j := i) h.frame.J hj' (by
      rw [Real.norm_eq_abs]
      exact g.dJ i hi)
  cases j with
  | t =>
    have ht := (hJ .t (by simp)).smul hi
    simp only [mul_zero, mul_one, zero_add] at ht
    exact ht.weaken (g.one.trans (le_add_of_nonneg_right hp))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he.le)
  | a =>
    have hJa : Along (fun t => q.J (line x .a t)) 1 P :=
      Along.of_partial (φ := q.J) (j := .a) h.frame.J hj' (by
        rw [Real.norm_eq_abs]
        exact g.dJa)
    have hσ : Along (fun t => (c q (line x .a t)).σ) (P*ε) (P*ε) :=
      Along.of_partial (φ := fun z => (c q z).σ) (j := .a) h.frame.drift
        (by rw [Real.norm_eq_abs]; exact g.sigma)
        (by rw [Real.norm_eq_abs]; exact g.dSigma .a)
    have hM : Along (fun t => (c q (line x .a t)).M) P (P*ε) :=
      Along.of_partial (φ := fun z => (c q z).M) (j := .a) h.frame.M g.M (g.dM .a)
    have ha := ((hJa.smul hσ).smul hi).add hM
    simp only [one_mul, mul_zero, mul_one, zero_add] at ha
    exact ha.weaken (add_le_add_right (mul_le_of_le_one_right hp hu) _)
      (by apply le_of_eq; ring)
  | y i =>
    have hD : Along (fun t => (c q (line x (.y i) t)).D i) P (P*ε) :=
      Along.of_partial (φ := fun z => (c q z).D i) (j := .y i) (h.frame.D i)
        (g.D i) (g.dD (.y i) i)
    have hy := (hJ (.y i) (by simp)).smul hD
    simp only [one_mul] at hy
    refine hy.weaken (le_add_of_nonneg_left hp) ?_
    calc
      _ = (P + P*P) * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp) he.le

/-- The metric sees only the physical component of the state derivative. -/
private theorem metric_line (h : Smooth q x) (j : Dir)
    (hd : ∀ i, ‖(gradient (state q) x i).1‖ ≤ D*ε)
    {B N : ℝ} (ha : ‖metric (q.U x)‖ ≤ B) (hb : StripNorm.derivativeNorm metric (q.U x) ≤ N) :
    Along (fun t => A q (line x j t)) B (N * (D*ε)) := by
  have hu := h.U.differentiableAt (by simp)
  have hm := (metric_smooth h.valid.ambient).differentiableAt (by simp)
  have hd' : ‖partialD j q.U x‖ ≤ D*ε := by
    have he := h.partial_comp (f := fun z : Q => z.1) differentiableAt_fst j
    rw [fderiv_fst] at he
    change partialD j q.U x = _ at he
    rw [he]
    exact hd _
  refine Along.of_partial (φ := metric ∘ q.U) (j := j) h.frame.A ha ?_
  rw [PressureEnergy.partial_eq (hm.comp x hu),fderiv_comp x hm hu,
    ContinuousLinearMap.comp_apply,← PressureEnergy.partial_eq hu j]
  exact (StripNorm.derivativeNorm_bound metric _ hd').trans
    (mul_le_mul_of_nonneg_right hb ((norm_nonneg _).trans hd'))

private theorem compact_C1 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E}
    (hs : IsCompact S) (f : E → F) (hf : ∀ z ∈ S, ContDiffAt ℝ 1 f z) :
    ∃ B N : ℝ, ∀ z ∈ S, ‖f z‖ ≤ B ∧ StripNorm.derivativeNorm f z ≤ N := by
  have hv : ContinuousOn f S := fun z hz =>
    (hf z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (StripNorm.derivativeNorm f) S := fun z hz =>
    (StripNorm.derivativeNorm_continuous (hf z hz)).continuousWithinAt
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hv
  obtain ⟨N,hN⟩ := hs.bddAbove_image hd
  exact ⟨B,N,fun z hz => ⟨hB z hz,hN ⟨z,hz,rfl⟩⟩⟩

/-- In the differentiated product A(·,Pu), the derivative falls on
either A or P. Both contributions are small. -/
private theorem matrix_cost {E F G I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup I] [NormedSpace ℝ I]
    (T : I →L[ℝ] F →L[ℝ] G) (a b r s : ℝ) :
    ∃ R ≥ (0:ℝ), ∀ {u : ℝ → I} {v : ℝ → E →L[ℝ] F} {ε : ℝ},
      0 ≤ ε → Along u a (b * ε) → Along v r (s * ε) →
      ‖deriv (fun t => (T (u t)).comp (v t)) 0‖ ≤ R * ε := by
  let R := ‖T‖ * b * r + ‖T‖ * a * s
  refine ⟨max 0 R,le_max_left _ _,?_⟩
  intro u v ε hε hp hm
  refine ((hp.linear T).comp hm).slope.trans ?_
  refine le_trans (b := R * ε) ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
  have hscale (z : ℝ) : z * (b * ε) * r + z * a * (s * ε) =
      (z * b * r + z * a * s) * ε := by ring
  exact le_of_eq (hscale ‖T‖)

variable {K : Set Q} {e : Eigen} {M L : ℝ}

/-- Uniformity in the chart, direction, and commutation word. -/
private theorem matrix_derivative (hk : IsCompact K) (ha : ∀ z ∈ K, z.1 ∈ Ω)
    (D P : ℝ) :
    ∃ R ≥ (0:ℝ), ∀ {q : Chart} {x : Point} {ε : ℝ},
      Smooth q x → state q x ∈ K → SmallChange.Bounds q x ε P → q.J x ≤ 1 →
      (∀ j, ‖(gradient (state q) x j).1‖ ≤ D*ε) → 0 < ε → ε ≤ 1 →
      ∀ (α : Word) (j : Dir),
        ‖deriv (ColumnFlux.matrixCurve ((base q).curve (field q α) x) ((base q).S x) j) 0‖ ≤
          R * ε := by
  let U := (Prod.fst : Q → State) '' K
  have hc : IsCompact U := hk.image continuous_fst
  have hΩ : ∀ z ∈ U, z ∈ Ω := by
    rintro _ ⟨z,hz,rfl⟩
    exact ha z hz
  obtain ⟨B,N,hB⟩ := compact_C1 hc metric (fun u hu =>
    (metric_smooth (hΩ u hu)).of_le (by simp))
  let T := (ContinuousLinearMap.compL ℝ State State ℝ).flip
  obtain ⟨R,hR,hcost⟩ := matrix_cost (E := State) T (P + P) (P + P*P + P) B (N*D)
  refine ⟨R,hR,?_⟩
  intro q x ε h hz hc hj hu he he' α j
  have hp := principal h hc hj he he' j
  obtain ⟨hv,hd⟩ := hB (q.U x) ⟨_,hz,rfl⟩
  have hm := metric_line h j hu hv hd
  rw [← mul_assoc] at hm
  exact hcost he.le hp hm

/-- The constant is chosen before ε and the word. In particular the
bound applies separately to Z and the two corrected transverse columns. -/
theorem bound (g : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hk : IsCompact K) (ha : ∀ z ∈ K, z.1 ∈ Ω) (D P : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ {q : Chart} {x : Point} {ε : ℝ},
      Smooth q x → state q x ∈ K → SmallChange.Bounds q x ε P → q.J x ≤ 1 →
      (∀ j, ‖(gradient (state q) x j).1‖ ≤ D*ε) → 0 < ε → ε ≤ 1 →
      ∀ (α : Word) (v : State), |Top.defect q α x v| ≤ C * ε * Top.A q x v v := by
  obtain ⟨R,hR,hm⟩ := matrix_derivative hk ha D P
  refine ⟨max 1 (4*R*L),le_max_left _ _,?_⟩
  intro q x ε h hz hc hj hu he he' α v
  let F := ColumnFlux.matrixCurve ((base q).curve (field q α) x) ((base q).S x)
  have one (j : Dir) : |deriv (F j) 0 v v| ≤ R * ε * ‖v‖^2 := by
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact ((deriv (F j) 0).le_opNorm₂ v v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hm h hz hc hj hu he he' α j) (norm_nonneg _)) (norm_nonneg _))
  have hsum : |Top.defect q α x v| ≤ 4 * R * ε * ‖v‖^2 := by
    unfold Top.defect ColumnFlux.defect
    rw [Fin.sum_univ_two]
    refine ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (one .t) (one .a)))
      ((abs_add_le _ _).trans (add_le_add (one (.y 0)) (one (.y 1)))))).trans ?_
    exact le_of_eq (by ring)
  have hv : ‖v‖^2 ≤ L * A q x v v := (g.form _ hz v).reverse
  have hp : 0 ≤ A q x v v := ConeSpeed.metric_nonneg h.valid.ambient _
  calc
    _ ≤ 4 * R * ε * (L * A q x v v) :=
      hsum.trans (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = (4 * R * L) * ε * A q x v v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le) hp

end MHDFourCusp.MHD.PressureWord.SmallDefect
end

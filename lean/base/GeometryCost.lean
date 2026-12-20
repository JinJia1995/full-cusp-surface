import GeoBounds
import Frame
import Pairing

/-!
# The integrated geometric coefficient terms in Section 9

The derivative word is fixed. Its graph increment is q. The complement
of the H projection controls j and k in the unweighted norm, and H controls
v and w in the norm with density J. Keeping the J factor in the pointwise
bound until this decomposition costs only half a power of the minimum
spacing. The result includes the sum of the absolute values of all rows.
-/

namespace Cusp.GeometryCost

open MeasureTheory Column Geometric Frame GeoBounds
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def data (q : Q ι E) : Column.Data ι E :=
  ⟨q.2.1.1, q.2.1.2, q.2.2.1, q.2.2.2⟩

theorem data_size (q : Q ι E) : Size (data q) ‖q - πH ι E q‖ ‖H ι E q‖ := by
  rw [complement, H_apply]
  have hg : ‖q.2.1‖ ≤ ‖(q.1, q.2.1, (0 : Normal.State ι E))‖ :=
    (norm_fst_le (q.2.1, (0 : Normal.State ι E))).trans
      (norm_snd_le (q.1, q.2.1, (0 : Normal.State ι E)))
  refine ⟨?_, fun i => ?_, norm_fst_le _, fun i => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_fst_le q.2.1).trans hg
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm q.2.1.2 i).trans ((norm_snd_le q.2.1).trans hg)
  · exact (norm_le_pi_norm q.2.2.2 i).trans (norm_snd_le q.2.2)

/-- Each summand is the explicit differentiated energy flux of GeoBounds. -/
def total (f : Forms ι E) (c : Coeff ι E) (δ : Dir ι → Variation ι E) (q : Q ι E) :=
  |remainder f c δ (spacing c δ (data q))| +
    ∑ i, |remainder f c δ (slope c δ (data q) i)|

theorem total_nonneg (f : Forms ι E) (c : Coeff ι E) (δ : Dir ι → Variation ι E)
    (q : Q ι E) : 0 ≤ total f c δ q :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

def multiplier (ι : Type*) [Fintype ι] (K B C : ℝ) :=
  (1 + (Fintype.card ι : ℝ)) * B * (1 + 4*K) * (C + 3/2)

def constant (ι : Type*) [Fintype ι] (K B C : ℝ) := 2 * multiplier ι K B C

variable {Ω : Type*} {μ w F K B C : ℝ} {J : Ω → ℝ}
  {c : Ω → Coeff ι E} {δ : Ω → Dir ι → Variation ι E} {f : Ω → Forms ι E}

/-- K bounds the primitive coefficients, B controls the norms of the
energy forms and their derivatives, and C occurs only in the spacing bound. -/
structure Setup (J : Ω → ℝ) (c : Ω → Coeff ι E) (δ : Ω → Dir ι → Variation ι E)
    (f : Ω → Forms ι E) (K B C : ℝ) : Prop where
  hK : 0 ≤ K
  hB : 0 ≤ B
  hC : 0 ≤ C
  spacing : ∀ z, (c z).J = J z
  bounds : ∀ z, Bounds (c z) (δ z) K
  forms : ∀ z, cost (f z) K ≤ B
  slope : ∀ z, |(δ z Dir.a).J| ≤ C * Real.sqrt (J z)

theorem multiplier_nonneg (ι : Type*) [Fintype ι] (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hC : 0 ≤ C) : 0 ≤ multiplier ι K B C := by
  unfold multiplier
  positivity

theorem constant_nonneg (ι : Type*) [Fintype ι] (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hC : 0 ≤ C) : 0 ≤ constant ι K B C :=
  mul_nonneg (by norm_num) (multiplier_nonneg ι hK hB hC)

theorem half_power (hμ : 0 < μ) (h1 : μ ≤ 1) (C : ℝ) :
    1 + (C + 1/2) / Real.sqrt μ ≤ (C + 3/2) * μ ^ (-1/2 : ℝ) := by
  have hr := Real.sqrt_pos.mpr hμ
  have hs := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_one] at hs
  rw [neg_div, Real.rpow_neg hμ.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
  linarith only [hs]

theorem pointwise (h : Setup J c δ f K B C) (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hm : ∀ z, μ ≤ J z) (z : Ω) (q : Q ι E) :
    |total (f z) (c z) (δ z) q| ≤ multiplier ι K B C * μ ^ (-1/2 : ℝ) *
      (‖q - πH ι E q‖^2 + J z * ‖H ι E q‖^2) := by
  rw [abs_of_nonneg (total_nonneg _ _ _ _)]
  have hp := geocoeff (f z) (h.bounds z) (data_size q)
  rw [h.spacing] at hp
  have hj := hμ.le.trans (hm z)
  have hk := h.hK
  have hb := h.hB
  have hcost := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.forms z) (show 0 ≤ 1 + (Fintype.card ι : ℝ) by positivity))
    (show 0 ≤ 1 + 4*K by positivity)
  have hw := close_weight hμ (hm z) h.hC (h.slope z) ‖q - πH ι E q‖ ‖H ι E q‖
  refine hp.trans ((mul_le_mul_of_nonneg_right hcost (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_right (half_power hμ h1 C) (by positivity)))
    (by positivity)).trans_eq ?_
  unfold multiplier
  ring

section Continuity

variable [TopologicalSpace Ω]

/-- These are exactly the primitive fields that occur in the differentiated
flux. Other entries of the graph equation play no role in its continuity. -/
structure Regular (c : Ω → Coeff ι E) (δ : Ω → Dir ι → Variation ι E)
    (f : Ω → Forms ι E) : Prop where
  J : Continuous (fun z => (c z).J)
  R : Continuous (fun z => (c z).R)
  Ri : ∀ i, Continuous (fun z => (c z).Ri i)
  V : Continuous (fun z => (c z).V)
  dJ : ∀ ν, Continuous (fun z => (δ z ν).J)
  dR : ∀ ν, Continuous (fun z => (δ z ν).R)
  dRi : ∀ ν i, Continuous (fun z => (δ z ν).Ri i)
  dV : ∀ ν, Continuous (fun z => (δ z ν).V)
  A : ∀ ν, Continuous (fun z => (f z).A ν)
  dA : ∀ ν, Continuous (fun z => (f z).dA ν)
  S : Continuous (fun z => (f z).S)
  dS : Continuous (fun z => (f z).dS)

theorem quadratic_continuous {A dA : Ω → Form E} {Y T : Ω → E}
    (ha : Continuous A) (hd : Continuous dA) (hy : Continuous Y) (ht : Continuous T) :
    Continuous (fun z => quadratic (A z) (dA z) (Y z) (T z)) :=
  (((hd.clm_apply hy).clm_apply hy).add ((ha.clm_apply ht).clm_apply hy)).add
    ((ha.clm_apply hy).clm_apply ht)

theorem Regular.piece_continuous (h : Regular c δ f) (p : Ω → Piece ι E)
    (hx : Continuous (fun z => (p z).X)) (hb : Continuous (fun z => (p z).b))
    (hd : ∀ ν, Continuous (fun z => (p z).dX ν)) :
    Continuous (fun z => remainder (f z) (c z) (δ z) (p z)) := by
  have hy : Continuous (fun z => (p z).H (c z)) := (h.J.smul hx).sub (hb.smul h.R)
  have ht (ν : Dir ι) : Continuous (fun z => (p z).T (c z) (δ z) ν) :=
    ((h.J.smul (hd ν)).add ((h.dJ ν).smul hx)).sub (hb.smul (h.dR ν))
  have hr (ν : Dir ι) := quadratic_continuous (h.A ν) (h.dA ν) hy (ht ν)
  unfold remainder normal
  dsimp only
  refine (((hr Dir.t).add (hr Dir.a)).add (continuous_finset_sum _ fun i _ =>
    hr (Dir.y i))).add ?_
  exact ((h.dJ Dir.a).mul ((h.S.clm_apply hx).clm_apply hx)).add
    (h.J.mul (quadratic_continuous h.S h.dS hx (hd Dir.a)))

/-- Thus the measurability assumption in the integral estimate follows
from continuity of the primitive fields and the commuted graph. -/
theorem Regular.total_continuous (h : Regular c δ f) {q : Ω → Q ι E} (cq : Continuous q) :
    Continuous (fun z => total (f z) (c z) (δ z) (q z)) := by
  have hk (i : ι) : Continuous (fun z => (data (q z)).k i) :=
    (continuous_apply i).comp cq.snd.fst.snd
  have hv : Continuous (fun z => (data (q z)).v) := cq.snd.snd.fst
  have hw (i : ι) : Continuous (fun z => (data (q z)).w i) :=
    (continuous_apply i).comp cq.snd.snd.snd
  have hs := h.piece_continuous (fun z => spacing (c z) (δ z) (data (q z)))
    ((h.J.smul hv).add (continuous_finset_sum _ fun i _ => (hk i).smul (h.Ri i)))
    cq.snd.fst.fst (fun ν => ((h.dJ ν).smul hv).add
      (continuous_finset_sum _ fun i _ => (hk i).smul (h.dRi ν i)))
  unfold total
  refine hs.abs.add (continuous_finset_sum _ fun i _ => ?_)
  exact (h.piece_continuous (fun z => slope (c z) (δ z) (data (q z)) i)
    ((hw i).sub ((hk i).smul h.V)) (hk i) (fun ν => ((hk i).smul (h.dV ν)).neg)).abs

end Continuity

section Integral

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m]

/-- A measurable remainder dominated by the two square densities is
integrable. Neither the derivative weight nor the energy is divided out. -/
theorem integrate {G U : Type*} [NormedAddCommGroup G] [NormedAddCommGroup U]
    {g : Ω → G} {u : Ω → U} {r : Ω → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hJ : ∀ z, 0 ≤ J z) (hw : 0 ≤ w)
    (cJ : Continuous J) (cg : Continuous g) (cu : Continuous u)
    (hr : AEStronglyMeasurable r m)
    (hp : ∀ z, |r z| ≤ D * (‖g z‖^2 + J z * ‖u z‖^2))
    (hg : w * Exchange.size m 1 g ≤ F) (hu : w * Exchange.size m J u ≤ F) :
    Integrable r m ∧ w^2 * (∫ z, |r z| ∂m) ≤ 2 * D * F^2 := by
  have hold (z : Ω) : |r z| ≤ D * ((1 : Ω → ℝ) z * ‖g z‖^2 + J z * ‖u z‖^2) := by
    simpa only [Pi.one_apply, one_mul] using hp z
  have ig := Slice.int_sq m (r := (1 : Ω → ℝ)) continuous_const cg
  have iu := Slice.int_sq m cJ cu
  have im := (ig.add iu).const_mul D
  have ir : Integrable r m := im.mono' hr (Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]
    exact hold z)
  have he := integral_mono ir.abs im hold
  rw [integral_const_mul, integral_add' ig iu,
    ← Exchange.size_sq (m := m) (J := 1) (Filter.Eventually.of_forall (fun _ => zero_le_one)) g,
    ← Exchange.size_sq (Filter.Eventually.of_forall hJ) u] at he
  have hgs : (w * Exchange.size m 1 g)^2 ≤ F^2 :=
    pow_le_pow_left₀ (mul_nonneg hw (Real.sqrt_nonneg _)) hg 2
  have hus : (w * Exchange.size m J u)^2 ≤ F^2 :=
    pow_le_pow_left₀ (mul_nonneg hw (Real.sqrt_nonneg _)) hu 2
  refine ⟨ir, (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hgs hus) hD]

theorem estimate {q : Ω → Q ι E} (h : Setup J c δ f K B C)
    (hμ : 0 < μ) (h1 : μ ≤ 1) (hm : ∀ z, μ ≤ J z) (hw : 0 ≤ w)
    (cJ : Continuous J) (cq : Continuous q)
    (hr : AEStronglyMeasurable (fun z => total (f z) (c z) (δ z) (q z)) m)
    (hg : w * Exchange.size m 1 (fun z => q z - πH ι E (q z)) ≤ F)
    (hu : w * Exchange.size m J (fun z => H ι E (q z)) ≤ F) :
    Integrable (fun z => total (f z) (c z) (δ z) (q z)) m ∧
    w^2 * (∫ z, |total (f z) (c z) (δ z) (q z)| ∂m) ≤
      constant ι K B C * μ ^ (-1/2 : ℝ) * F^2 := by
  have hd := mul_nonneg (multiplier_nonneg ι h.hK h.hB h.hC)
    (Real.rpow_pos_of_pos hμ (-1/2)).le
  simpa only [constant, mul_assoc] using
    integrate hd (fun z => hμ.le.trans (hm z)) hw cJ
      (cq.sub ((πH ι E).continuous.comp cq)) ((H ι E).continuous.comp cq)
      hr (fun z => pointwise h hμ h1 hm z (q z)) hg hu

/-- The two controls can have different constants. We combine these
constants once for the family and keep the same derivative weight. -/
theorem family {T : Type*} {P : Slice.Family T Ω} {d n p : ℕ} {q : T → Ω → Q ι E}
    {c : T → Ω → Coeff ι E} {δ : T → Ω → Dir ι → Variation ι E} {f : T → Ω → Forms ι E}
    (h : ∀ s, Setup (P.J s) (c s) (δ s) (f s) K B C)
    (cq : ∀ s, Continuous (q s))
    (hr : ∀ s, AEStronglyMeasurable (fun z => total (f s z) (c s z) (δ s z) (q s z)) m)
    (hg : Slice.Control m (Selection.flat P) (Slice.weight P d n p)
      (fun s z => q s z - πH ι E (q s z)))
    (hu : Slice.Control m P (Slice.weight P d n p) (fun s z => H ι E (q s z))) :
    Pairing.Estimate m P d n p (-1/2) (fun s z => total (f s z) (c s z) (δ s z) (q s z)) := by
  have hw (s : T) := (Slice.positive P d n p s).le
  obtain ⟨G,hG,hg'⟩ := hg.estimate hw (fun s => (cq s).sub ((πH ι E).continuous.comp (cq s)))
  obtain ⟨U,hU,hu'⟩ := hu.estimate hw (fun s => (H ι E).continuous.comp (cq s))
  refine ⟨|constant ι K B C| * (G+U)^2, by positivity, ?_⟩
  intro s
  have h₁ : G * P.F s ≤ (G+U) * P.F s :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hU) (P.nonneg s)
  have h₂ : U * P.F s ≤ (G+U) * P.F s :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hG) (P.nonneg s)
  obtain ⟨hi,he⟩ := estimate (h s) (P.pos s) (P.small s) (P.lo s) (hw s) (P.cont s)
    (cq s) (hr s) ((hg' s).trans h₁) ((hu' s).trans h₂)
  refine ⟨hi,he.trans_eq ?_⟩
  rw [abs_of_nonneg (constant_nonneg ι (h s).hK (h s).hB (h s).hC)]
  ring

end Integral
end
end Cusp.GeometryCost

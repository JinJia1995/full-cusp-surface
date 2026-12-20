import Exchange
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Products on a time slice in Sections 7 and 8

All products are of real components. A finite index set labels occurrences,
so two factors may represent the same field. The quantity
Exchange.size m J f is the square root of the integral of J times |f|².
Taking J = 1 gives the ordinary L² norm.

When at most one factor is high, we retain one perturbation in L². For
several high factors we use a spatial embedding bound on each one. We
derive the powers of μ from the orders of the factors in both arguments.
-/

namespace Cusp.Product
noncomputable section
open MeasureTheory Weights
open Exchange (size size_sq)

variable {Ω ι : Type*} [MeasurableSpace Ω] {m : Measure Ω}
variable {J K h g : Ω → ℝ} {S : Finset ι} {f : ι → Ω → ℝ} {C : ι → ℝ}
variable {μ F n p a t s : ℝ}

/-- Integrability of the square in the density used to define the size. -/
def Square (m : Measure Ω) (J h : Ω → ℝ) : Prop :=
  Integrable (fun z => J z * ‖h z‖ ^ 2) m

/-- Separate essential bounds on the factors. No common exceptional set
or bound on the product is required. -/
structure Bounded (m : Measure Ω) (S : Finset ι) (f : ι → Ω → ℝ) (C : ι → ℝ) : Prop where
  nonneg : ∀ i ∈ S, 0 ≤ C i
  meas : ∀ i ∈ S, AEMeasurable (f i) m
  bound : ∀ i ∈ S, ∀ᵐ z ∂m, |f i z| ≤ C i

theorem Bounded.product (H : Bounded m S f C) :
    ∀ᵐ z ∂m, |∏ i ∈ S, f i z| ≤ ∏ i ∈ S, C i := by
  have hall : ∀ᵐ z ∂m, ∀ i ∈ S, |f i z| ≤ C i :=
    (ae_ball_iff S.finite_toSet.countable).mpr H.bound
  filter_upwards [hall] with z hz
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) hz

/-- A pointwise comparison of the squared densities proves integrability
of the smaller density and an estimate on its square root integral. -/
theorem compare {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ᵐ z ∂m, 0 ≤ J z) (hK : ∀ᵐ z ∂m, 0 ≤ K z)
    (ih : Square m J h) (mg : AEMeasurable (fun z => K z * ‖g z‖ ^ 2) m)
    (hp : ∀ᵐ z ∂m, K z * ‖g z‖ ^ 2 ≤ A^2 * (J z * ‖h z‖ ^ 2)) :
    Square m K g ∧ size m K g ≤ A * size m J h := by
  unfold Square at *
  have ig : Integrable (fun z => K z * ‖g z‖ ^ 2) m := by
    apply (ih.const_mul (A^2)).mono' mg.aestronglyMeasurable
    filter_upwards [hK, hp] with z hk hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (sq_nonneg _))]
    exact hz
  refine ⟨ig, le_of_sq_le_sq ?_ (mul_nonneg hA (Real.sqrt_nonneg _))⟩
  rw [mul_pow, size_sq hK, size_sq hJ, ← integral_const_mul]
  exact integral_mono_ae ig (ih.const_mul _) hp

/-- Put all bounded factors into L∞, leaving h in L². -/
theorem bounded_product (H : Bounded m S f C) (hJ : ∀ᵐ z ∂m, 0 ≤ J z)
    (ih : Square m J h) :
    Square m J (fun z => h z * ∏ i ∈ S, f i z) ∧
    size m J (fun z => h z * ∏ i ∈ S, f i z) ≤ size m J h * ∏ i ∈ S, C i := by
  rw [mul_comm (size m J h)]
  apply compare (Finset.prod_nonneg H.nonneg) hJ hJ ih
  · unfold Square at ih
    have hm := S.aemeasurable_prod H.meas
    have he : (fun z => J z * ‖h z * ∏ i ∈ S, f i z‖ ^ 2) =
        (fun z => (J z * ‖h z‖ ^ 2) * ‖∏ i ∈ S, f i z‖ ^ 2) := by
      funext z
      rw [norm_mul, mul_pow, mul_assoc]
    rw [he]
    exact ih.aemeasurable.mul (hm.norm.pow_const 2)
  · filter_upwards [hJ, H.product] with z hj hz
    rw [norm_mul, mul_pow, ← mul_assoc, mul_comm ((∏ i ∈ S, C i)^2)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hj (sq_nonneg _))
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz _

/-- Removing the square root of the spacing costs μ to the power -1/2.
This also proves ordinary square integrability from the weighted one. -/
theorem remove_density (hμ : 0 < μ) (hJ : ∀ᵐ z ∂m, μ ≤ J z)
    (mh : AEMeasurable h m) (ih : Square m J h) :
    Square m 1 h ∧ size m 1 h ≤ μ ^ (-(1/2) : ℝ) * size m J h := by
  have hj := hJ.mono fun _ hz => hμ.le.trans hz
  apply compare (Real.rpow_pos_of_pos hμ _).le hj
    (Filter.Eventually.of_forall fun _ => zero_le_one) ih
  · simp only [Pi.one_apply, one_mul]
    exact mh.norm.pow_const 2
  · filter_upwards [hJ] with z hz
    rw [one_mul, sq (μ ^ (-(1/2) : ℝ)), ← Real.rpow_add hμ,
      show (-(1/2) : ℝ) + -(1/2) = -1 by norm_num, Real.rpow_neg hμ.le, Real.rpow_one,
      ← div_eq_inv_mul]
    exact (le_div_iff₀ hμ).mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hz (sq_nonneg _))

/-- Transfer an L² bound between derivative weights after paying a density
cost δ. It is enough to have a lower bound r on the exponent left over. -/
theorem transfer {A B δ r X : ℝ} (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hx : 0 ≤ X) (h : μ ^ B * X ≤ F) (hr : r ≤ A - B - δ) :
    μ ^ A * (μ ^ (-δ) * X) ≤ μ ^ r * F := by
  calc
    _ = μ ^ (A - B - δ) * (μ ^ B * X) := by
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hμ, ← Real.rpow_add hμ,
        show A + -δ = A - B - δ + B by ring]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hμ h1 hr) h
      (mul_nonneg (Real.rpow_pos_of_pos hμ _).le hx) (Real.rpow_pos_of_pos hμ _).le

/-- Retain a single factor in the density J. All other factors are bounded
and their contribution is a product of constants. -/
theorem retained {r : ℝ} (H : Bounded m S f C) (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hJ : ∀ᵐ z ∂m, μ ≤ J z) (mh : AEMeasurable h m) (ih : Square m J h)
    (he : ρ μ s a t * size m J h ≤ F) (hr : r ≤ b s n p - b s a t - 1/2) :
    ρ μ s n p * size m 1 (fun z => h z * ∏ i ∈ S, f i z) ≤
      μ ^ r * F * ∏ i ∈ S, C i := by
  obtain ⟨ih', hh⟩ := remove_density hμ hJ mh ih
  have hp := (bounded_product H (Filter.Eventually.of_forall fun _ => zero_le_one) ih').2
  refine (mul_le_mul_of_nonneg_left hp (show 0 ≤ ρ μ s n p from
    (Real.rpow_pos_of_pos hμ _).le)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg H.nonneg)
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ ρ μ s n p from
    (Real.rpow_pos_of_pos hμ _).le)).trans
      (transfer hμ h1 (Real.sqrt_nonneg _) he hr)

/-- The rough commutator may increase the time count by one. -/
theorem retained_rough (H : Bounded m S f C) (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hJ : ∀ᵐ z ∂m, μ ≤ J z) (mh : AEMeasurable h m) (ih : Square m J h)
    (he : ρ μ s a t * size m J h ≤ F) (ha : a ≤ n) (ht : t ≤ p + 1) :
    ρ μ s n p * size m 1 (fun z => h z * ∏ i ∈ S, f i z) ≤
      μ ^ (-4/5 : ℝ) * F * ∏ i ∈ S, C i :=
  retained H hμ h1 hJ mh ih he (by linarith only [commutator_cost s ha ht])

/-- The sharper remainder in Section 8 has no perturbation of order n.
The exponent 3/5 left by the order gap pays for removing the density. -/
theorem retained_top (H : Bounded m S f C) (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hJ : ∀ᵐ z ∂m, μ ≤ J z) (mh : AEMeasurable h m) (ih : Square m J h)
    (he : ρ μ s a t * size m J h ≤ F) (hn : 2 ≤ 9/10 * n - 6/5 * s)
    (hp : 0 ≤ p) (ha : a ≤ n - 1) (ht : t ≤ p + 1) :
    ρ μ s n p * size m 1 (fun z => h z * ∏ i ∈ S, f i z) ≤
      μ ^ (1/10 : ℝ) * F * ∏ i ∈ S, C i :=
  retained H hμ h1 hJ mh ih he (single_factor_gain hn hp ha ht)

/-- For a composition the density stays on the product. Taking J = 1
also gives the unweighted version for a retained geometric factor. -/
theorem retained_composition (H : Bounded m S f C) (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hJ : ∀ᵐ z ∂m, 0 ≤ J z) (ih : Square m J h)
    (he : ρ μ s a t * size m J h ≤ F) (ha : a ≤ n) (ht : t ≤ p) :
    ρ μ s n p * size m J (fun z => h z * ∏ i ∈ S, f i z) ≤ F * ∏ i ∈ S, C i := by
  have hw : ρ μ s n p ≤ ρ μ s a t :=
    Real.rpow_le_rpow_of_exponent_ge hμ h1 (b_mono s ha ht)
  refine (mul_le_mul_of_nonneg_left (bounded_product H hJ ih).2
    (show 0 ≤ ρ μ s n p from (Real.rpow_pos_of_pos hμ _).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)).trans he)
    (Finset.prod_nonneg H.nonneg)

/-- The contribution of the essential bounds to the weighted product.
The two smallness assumptions are used separately for the two powers. -/
theorem product_cost {A : ℝ} (e : ι → ℝ) (hS : 2 ≤ S.card)
    (hC : ∀ i ∈ S, 0 ≤ C i)
    (hμ : 0 < μ) (h1 : μ ≤ 1) (hF : 0 ≤ F) (hF1 : F ≤ 1)
    (hgap : 2 ≤ A - ∑ i ∈ S, e i) :
    μ ^ A * (∏ i ∈ S, C i * F * μ ^ (-e i)) ≤ (∏ i ∈ S, C i) * μ^2 * F^2 := by
  have hu : μ ^ (A - ∑ i ∈ S, e i) ≤ μ^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hμ h1 hgap
  have hp : F ^ S.card ≤ F ^ 2 := pow_le_pow_of_le_one hF hF1 hS
  have hc := Finset.prod_nonneg hC
  calc
    _ = (∏ i ∈ S, C i) * μ ^ (A - ∑ i ∈ S, e i) * F ^ S.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        ← Real.rpow_sum_of_pos hμ (fun i => -e i), Finset.sum_neg_distrib,
        sub_eq_add_neg, Real.rpow_add hμ]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hu hc) hp
      (pow_nonneg hF _) (mul_nonneg hc (sq_nonneg _))

section FiniteSlice

variable [IsFiniteMeasure m] {B : ℝ}

/-- A bounded coefficient on the finite slice supplies its volume factor. -/
theorem size_sup (mJ : AEMeasurable J m) (hJ : ∀ᵐ z ∂m, 0 ≤ J z ∧ J z ≤ 1)
    (mg : AEMeasurable g m) (hB : 0 ≤ B) (hg : ∀ᵐ z ∂m, |g z| ≤ B) :
    Square m J g ∧ size m J g ≤ Real.sqrt (m.real Set.univ) * B := by
  have hi : Square m 1 (1 : Ω → ℝ) := by
    simp only [Square, Pi.one_apply, norm_one, one_pow, one_mul]
    exact integrable_const _
  have hs : size m 1 (1 : Ω → ℝ) = Real.sqrt (m.real Set.univ) := by
    simp [size, integral_const]
  rw [← hs, mul_comm _ B]
  apply compare hB (Filter.Eventually.of_forall fun _ => zero_le_one)
    (hJ.mono fun _ hz => hz.1) hi (mJ.mul (mg.norm.pow_const 2))
  filter_upwards [hJ, hg] with z hj hz
  simp only [Pi.one_apply, norm_one, one_pow, one_mul, mul_one, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (sq_nonneg _) hj.2).trans
    (pow_le_pow_left₀ (abs_nonneg _) hz 2)

/-- A product of at least two high factors times a bounded coefficient.
The spatial orders u may differ between factors. We keep J on the left
for a composition and set it to one for an ordinary L² estimate. -/
theorem several_composition {d : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S.card)
    (o q u C : ι → ℝ) (ho : ∑ i ∈ S, o i ≤ n + 1) (hq : ∑ i ∈ S, q i ≤ p + 1)
    (hh : ∀ i ∈ S, 7 * (sob d : ℝ) ≤ o i) (ht : ∀ i ∈ S, 0 ≤ q i)
    (hu : ∀ i ∈ S, u i ≤ (sob d : ℝ)) (hC : ∀ i ∈ S, 0 ≤ C i)
    (hμ : 0 < μ) (h1 : μ ≤ 1) (hF : 0 ≤ F) (hF1 : F ≤ 1)
    (mJ : AEMeasurable J m) (hJ : ∀ᵐ z ∂m, 0 ≤ J z ∧ J z ≤ 1)
    (mg : AEMeasurable g m) (hB : 0 ≤ B) (hg : ∀ᵐ z ∂m, |g z| ≤ B)
    (H : Bounded m S f (fun i => C i * F * μ ^ (-(b (s₀ d) (o i + u i) (q i) + 1/2)))) :
    ρ μ (s₀ d) n p * size m J (fun z => g z * ∏ i ∈ S, f i z) ≤
      Real.sqrt (m.real Set.univ) * B * (∏ i ∈ S, C i) * μ^2 * F^2 := by
  obtain ⟨ig, hg'⟩ := size_sup mJ hJ mg hB hg
  have hp := (bounded_product H (hJ.mono fun _ hz => hz.1) ig).2
  let e := fun i => b (s₀ d) (o i + u i) (q i) + 1/2
  have hgap : 2 ≤ b (s₀ d) n p - ∑ i ∈ S, e i :=
    (show (2 : ℝ) ≤ 19/5 by norm_num).trans (several_high hd S hS o q u ho hq hh ht hu)
  have hc := product_cost e hS hC hμ h1 hF hF1 hgap
  have hcost := mul_le_mul hg' hc
    (mul_nonneg (Real.rpow_pos_of_pos hμ _).le (Finset.prod_nonneg H.nonneg))
    (mul_nonneg (Real.sqrt_nonneg _) hB)
  refine (mul_le_mul_of_nonneg_left hp (show 0 ≤ ρ μ (s₀ d) n p from
    (Real.rpow_pos_of_pos hμ _).le)).trans ?_
  unfold ρ
  rw [mul_left_comm, mul_assoc _ _ (F^2), mul_assoc _ _ (μ^2 * F^2)]
  rw [mul_assoc _ (μ^2) (F^2)] at hcost
  exact hcost

/-- The same bound with the full spacing removed. -/
theorem several {d : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S.card)
    (o q u C : ι → ℝ) (ho : ∑ i ∈ S, o i ≤ n + 1) (hq : ∑ i ∈ S, q i ≤ p + 1)
    (hh : ∀ i ∈ S, 7 * (sob d : ℝ) ≤ o i) (ht : ∀ i ∈ S, 0 ≤ q i)
    (hu : ∀ i ∈ S, u i ≤ (sob d : ℝ)) (hC : ∀ i ∈ S, 0 ≤ C i)
    (hμ : 0 < μ) (h1 : μ ≤ 1) (hF : 0 ≤ F) (hF1 : F ≤ 1)
    (mg : AEMeasurable g m) (hB : 0 ≤ B) (hg : ∀ᵐ z ∂m, |g z| ≤ B)
    (H : Bounded m S f (fun i => C i * F * μ ^ (-(b (s₀ d) (o i + u i) (q i) + 1/2)))) :
    ρ μ (s₀ d) n p * size m 1 (fun z => g z * ∏ i ∈ S, f i z) ≤
      Real.sqrt (m.real Set.univ) * B * (∏ i ∈ S, C i) * μ^2 * F^2 :=
  several_composition hd hS o q u C ho hq hh ht hu hC hμ h1 hF hF1
    aemeasurable_const (Filter.Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩) mg hB hg H

end FiniteSlice


/-- If two factors are high, the full spatial Sobolev order fits below n
for each of them. The second factor is selected from S, not supplied in
the order bound. -/
theorem room {d : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S.card)
    (o : ι → ℝ) (ho : ∑ i ∈ S, o i ≤ n + 1)
    (hh : ∀ i ∈ S, 7 * (sob d : ℝ) ≤ o i) {i : ι} (hi : i ∈ S) :
    o i + sob d ≤ n := by
  classical
  obtain ⟨j, hj, hji⟩ := Finset.exists_ne_of_one_lt_card hS i
  have hp : ∀ k ∈ S, 0 ≤ o k := fun k hk => by linarith only [hh k hk, sob_ge_two hd]
  have hsub : ({i, j} : Finset ι) ⊆ S := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  have hc := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hp k hk)).trans ho
  rw [Finset.sum_pair (Ne.symm hji)] at hc
  exact room_for_embedding (sob_ge_two hd) (hh j hj) hc

/-- Apply a spatial embedding estimate at one factor. The index j labels
the additional spatial derivatives. Only the L² data, with their original
weights, enter the right side of the embedding hypothesis. -/
theorem spatial_bound {κ : Type*} (T : Finset κ) (v : κ → Ω → ℝ) (u : κ → ℝ)
    {D r : ℝ} (hD : 0 ≤ D) (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hJ : ∀ᵐ z ∂m, μ ≤ J z)
    (hu : ∀ j ∈ T, u j ≤ r) (mv : ∀ j ∈ T, AEMeasurable (v j) m)
    (iv : ∀ j ∈ T, Square m J (v j))
    (hv : ∀ j ∈ T, ρ μ s (a + u j) t * size m J (v j) ≤ F)
    (hemb : ∀ᵐ z ∂m, |g z| ≤ D * ∑ j ∈ T, size m 1 (v j)) :
    ∀ᵐ z ∂m, |g z| ≤ D * T.card * F * μ ^ (-(b s (a + r) t + 1/2)) := by
  have hj : ∀ j ∈ T, size m 1 (v j) ≤ μ ^ (-(b s (a + r) t + 1/2)) * F := by
    intro j hmem
    have hc : -(b s (a + r) t + 1/2) ≤ 0 - b s (a + u j) t - 1/2 := by
      linarith only [b_mono s (add_le_add (le_refl a) (hu j hmem)) (le_refl t)]
    have hw := transfer hμ h1 (Real.sqrt_nonneg _) (hv j hmem) hc
    rw [Real.rpow_zero, one_mul] at hw
    exact (remove_density hμ hJ (mv j hmem) (iv j hmem)).2.trans hw
  have hs := Finset.sum_le_sum hj
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  filter_upwards [hemb] with z hz
  refine hz.trans ((mul_le_mul_of_nonneg_left hs hD).trans ?_)
  exact le_of_eq (by ring)

/-- Build the essential bounds needed by the product estimate. An energy
input for v i j is required only if its order is at most n. The preceding
order calculation supplies this condition for every i and j. -/
theorem high_bounds {κ : Type*} {d : ℕ} (hd : 2 ≤ d) (hS : 2 ≤ S.card)
    (o q D : ι → ℝ) (ho : ∑ i ∈ S, o i ≤ n + 1)
    (hh : ∀ i ∈ S, 7 * (sob d : ℝ) ≤ o i) (hD : ∀ i ∈ S, 0 ≤ D i)
    (hμ : 0 < μ) (h1 : μ ≤ 1) (hF : 0 ≤ F) (hJ : ∀ᵐ z ∂m, μ ≤ J z)
    (T : Finset κ) (v : ι → κ → Ω → ℝ) (u : κ → ℝ)
    (hu : ∀ j ∈ T, u j ≤ (sob d : ℝ))
    (mf : ∀ i ∈ S, AEMeasurable (f i) m)
    (mv : ∀ i ∈ S, ∀ j ∈ T, AEMeasurable (v i j) m)
    (iv : ∀ i ∈ S, ∀ j ∈ T, Square m J (v i j))
    (hv : ∀ i ∈ S, ∀ j ∈ T, o i + u j ≤ n →
      ρ μ (s₀ d) (o i + u j) (q i) * size m J (v i j) ≤ F)
    (hemb : ∀ i ∈ S, ∀ᵐ z ∂m, |f i z| ≤ D i * ∑ j ∈ T, size m 1 (v i j)) :
    Bounded m S f (fun i => D i * T.card * F *
      μ ^ (-(b (s₀ d) (o i + sob d) (q i) + 1/2))) := by
  refine ⟨?_, mf, ?_⟩
  · intro i hi
    exact mul_nonneg (mul_nonneg (mul_nonneg (hD i hi) (Nat.cast_nonneg _)) hF)
      (Real.rpow_pos_of_pos hμ _).le
  · intro i hi
    apply spatial_bound T (v i) u (hD i hi) hμ h1 hJ hu (mv i hi) (iv i hi) _ (hemb i hi)
    intro j hj
    exact hv i hi j hj ((add_le_add (le_refl (o i)) (hu j hj)).trans (room hd hS o ho hh hi))


/-- If the time count is unchanged or smaller, only the half power from
the density is needed in the unweighted norm. -/
theorem retained_state (H : Bounded m S f C) (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hJ : ∀ᵐ z ∂m, μ ≤ J z) (mh : AEMeasurable h m) (ih : Square m J h)
    (he : ρ μ s a t * size m J h ≤ F) (ha : a ≤ n) (ht : t ≤ p) :
    ρ μ s n p * size m 1 (fun z => h z * ∏ i ∈ S, f i z) ≤
      μ ^ (-1/2 : ℝ) * F * ∏ i ∈ S, C i :=
  retained H hμ h1 hJ mh ih he (by linarith only [b_mono s ha ht])

/-- A geometric factor carries no spacing in the original norm.
It costs at most 3/10 when the time count can increase by one. -/
theorem retained_geometry (H : Bounded m S f C) (hμ : 0 < μ) (h1 : μ ≤ 1)
    (ih : Square m 1 h) (he : ρ μ s a t * size m 1 h ≤ F)
    (ha : a ≤ n) (ht : t ≤ p + 1) :
    ρ μ s n p * size m 1 (fun z => h z * ∏ i ∈ S, f i z) ≤
      μ ^ (-3/10 : ℝ) * F * ∏ i ∈ S, C i := by
  have hp := (bounded_product H (Filter.Eventually.of_forall fun _ => zero_le_one) ih).2
  have hr : -3/10 ≤ b s n p - b s a t - 0 := by linarith only [commutator_cost s ha ht]
  have hw := transfer hμ h1 (Real.sqrt_nonneg _) he hr
  rw [neg_zero, Real.rpow_zero, one_mul] at hw
  refine (mul_le_mul_of_nonneg_left hp (show 0 ≤ ρ μ s n p from
    (Real.rpow_pos_of_pos hμ _).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (Finset.prod_nonneg H.nonneg)

/-- The quadratic smallness for several high factors also gives any of
the preceding linear estimates, including the 1/10 remainder gain. -/
theorem relax_several {r : ℝ} (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hF : 0 ≤ F) (hF1 : F ≤ 1) (hr : r ≤ 2) :
    μ ^ 2 * F ^ 2 ≤ μ ^ r * F := by
  have hx : μ ^ 2 ≤ μ ^ r := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hμ h1 hr
  have hy : F ^ 2 ≤ F := by rw [sq]; exact mul_le_of_le_one_right hF hF1
  exact mul_le_mul hx hy (sq_nonneg _) (Real.rpow_pos_of_pos hμ _).le

end
end Cusp.Product

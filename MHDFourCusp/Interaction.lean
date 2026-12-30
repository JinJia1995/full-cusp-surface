import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-!
# Interaction of plane waves

Section 3, equations `ip:cons` and `ip:graph`. The state space can be the four-dimensional
invariant block of the longitudinal MHD equations. Time is the first coordinate.
The equation is required only in a neighbourhood of the point under consideration.

The derivative of a left eigenrow is a bilinear form. Its alternating part is
responsible for the cancellation of every square in the conservation law.
-/

namespace MHDFourCusp.Interaction

open Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The exterior derivative of a row at a state. -/
def exterior (ℓ : E → E →L[ℝ] ℝ) (u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ ℓ u - (fderiv ℝ ℓ u).flip

theorem exterior_apply (ℓ : E → E →L[ℝ] ℝ) (u v w : E) :
    exterior ℓ u v w = fderiv ℝ ℓ u v w - fderiv ℝ ℓ u w v := rfl

@[simp] theorem exterior_diag (ℓ : E → E →L[ℝ] ℝ) (u v : E) :
    exterior ℓ u v v = 0 := by rw [exterior_apply, sub_self]

theorem exterior_swap (ℓ : E → E →L[ℝ] ℝ) (u v w : E) :
    exterior ℓ u v w = -exterior ℓ u w v := by
  rw [exterior_apply, exterior_apply, neg_sub]

/-- Pair the two orderings of distinct indices, using a fixed enumeration. -/
theorem sum_pairs (F : ι → ι → ℝ) (hd : ∀ j, F j j = 0) :
    ∑ j, ∑ k, F j k = ∑ j, ∑ k with j < k, (F j k + F k j) := by
  have split (j k : ι) :
      F j k = (if j < k then F j k else 0) + (if k < j then F j k else 0) := by
    rcases lt_trichotomy j k with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst k
      simp [hd]
    · simp [h, not_lt.mpr h.le]
  calc
    _ = ∑ j, ∑ k, ((if j < k then F j k else 0) + (if k < j then F j k else 0)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => split j k
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_filter]
      congr 1
      exact Finset.sum_comm

/-- The algebraic cancellation at one state. No division by a speed gap is used. -/
theorem paired_expansion
    (ℓ : E → E →L[ℝ] ℝ) (u z : E) (C : E →L[ℝ] E)
    (r : ι → E) (c w : ι → ℝ) (s : ℝ)
    (hz : z = ∑ j, w j • r j) (he : ∀ j, C (r j) = c j • r j) :
    exterior ℓ u (s • z - C z) z =
      ∑ j, ∑ k with j < k, (c k - c j) * exterior ℓ u (r j) (r k) * w j * w k := by
  have decomp : s • z - C z = ∑ j, ((s - c j) * w j) • r j := by
    rw [hz, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, he, smul_smul, smul_smul, sub_mul, sub_smul, mul_comm (c j)]
  let F := fun j k => ((s - c j) * w j) * (w k * exterior ℓ u (r j) (r k))
  calc
    _ = ∑ j, ∑ k, F j k := by
      rw [decomp, map_sum, ContinuousLinearMap.sum_apply, hz]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [F, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, map_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_pairs F (by intro j; simp [F])]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only [F]
      rw [exterior_swap ℓ u (r k) (r j)]
      ring

/-- Projection of a directional derivative of the state onto a row. -/
def component (ℓ : E → E →L[ℝ] ℝ) (U : ℝ × ℝ → E) (v p : ℝ × ℝ) : ℝ :=
  ℓ (U p) (fderiv ℝ U p v)

theorem component_derivative {ℓ : E → E →L[ℝ] ℝ} {U : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hℓ : DifferentiableAt ℝ ℓ (U p)) (v w : ℝ × ℝ) :
    fderiv ℝ (component ℓ U v) p w =
      ℓ (U p) (fderiv ℝ (fderiv ℝ U) p w v) +
      fderiv ℝ ℓ (U p) (fderiv ℝ U p w) (fderiv ℝ U p v) := by
  have h₁ := hℓ.hasFDerivAt.comp p (hU.differentiableAt (by decide)).hasFDerivAt
  have h₂ := ((hU.fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have hd := (h₁.clm_apply h₂).fderiv
  simpa [component, Function.comp_def] using DFunLike.congr_fun hd w

theorem component_differentiable {ℓ : E → E →L[ℝ] ℝ} {U : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hℓ : DifferentiableAt ℝ ℓ (U p)) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (component ℓ U v) p :=
  (hℓ.comp p (hU.differentiableAt (by decide))).clm_apply
    (((hU.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
      (differentiableAt_const v))

/-- The two terms with the Hessian of the state cancel by symmetry. -/
theorem curl {ℓ : E → E →L[ℝ] ℝ} {U : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hℓ : DifferentiableAt ℝ ℓ (U p)) (v w : ℝ × ℝ) :
    fderiv ℝ (component ℓ U w) p v - fderiv ℝ (component ℓ U v) p w =
      exterior ℓ (U p) (fderiv ℝ U p v) (fderiv ℝ U p w) := by
  have hsymm := hU.isSymmSndFDerivAt (by simp)
  rw [component_derivative hU hℓ, component_derivative hU hℓ,
    hsymm v w, exterior_apply]
  ring

/-- The left eigenrow is needed throughout a neighbourhood because its flux is
differentiated. The right eigenvectors are only needed at the point. -/
theorem conservation
    {ℓ : E → E →L[ℝ] ℝ} {U : ℝ × ℝ → E} {p : ℝ × ℝ}
    {C : E → E →L[ℝ] E} {s : E → ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hℓ : DifferentiableAt ℝ ℓ (U p))
    (hpde : ∀ᶠ q in 𝓝 p, fderiv ℝ U q (1,0) = -C (U q) (fderiv ℝ U q (0,1)))
    (hrow : ∀ᶠ q in 𝓝 p, ∀ z, ℓ (U q) (C (U q) z) = s (U q) * ℓ (U q) z) :
    fderiv ℝ (component ℓ U (0,1)) p (1,0) +
      fderiv ℝ (fun q => s (U q) * component ℓ U (0,1) q) p (0,1) =
    exterior ℓ (U p) (s (U p) • fderiv ℝ U p (0,1) - C (U p) (fderiv ℝ U p (0,1)))
      (fderiv ℝ U p (0,1)) := by
  have hflux : (fun q => s (U q) * component ℓ U (0,1) q) =ᶠ[𝓝 p]
      (fun q => -component ℓ U (1,0) q) := by
    filter_upwards [hpde, hrow] with q eqn row
    simp only [component, eqn, map_neg, row, neg_neg]
  have ht := hpde.self_of_nhds
  rw [hflux.fderiv_eq, fderiv_neg, ContinuousLinearMap.neg_apply, ← sub_eq_add_neg,
    curl hU hℓ, ht]
  simp only [map_neg, ContinuousLinearMap.neg_apply, map_sub, ContinuousLinearMap.sub_apply,
    map_smul, ContinuousLinearMap.smul_apply, exterior_diag, smul_zero, zero_sub]

/-- Equation `ip:cons`. The source contains only products of distinct families. -/
theorem conservation_pairs
    {ℓ : E → E →L[ℝ] ℝ} {U : ℝ × ℝ → E} {p : ℝ × ℝ}
    {C : E → E →L[ℝ] E} {s : E → ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hℓ : DifferentiableAt ℝ ℓ (U p))
    (hpde : ∀ᶠ q in 𝓝 p, fderiv ℝ U q (1,0) = -C (U q) (fderiv ℝ U q (0,1)))
    (hrow : ∀ᶠ q in 𝓝 p, ∀ z, ℓ (U q) (C (U q) z) = s (U q) * ℓ (U q) z)
    (r : ι → E) (c w : ι → ℝ)
    (hz : fderiv ℝ U p (0,1) = ∑ j, w j • r j)
    (he : ∀ j, C (U p) (r j) = c j • r j) :
    fderiv ℝ (component ℓ U (0,1)) p (1,0) +
      fderiv ℝ (fun q => s (U q) * component ℓ U (0,1) q) p (0,1) =
      ∑ j, ∑ k with j < k, (c k - c j) * exterior ℓ (U p) (r j) (r k) * w j * w k := by
  rw [conservation hU hℓ hpde hrow, paired_expansion ℓ _ _ _ r c w _ hz he]

/-- The graph map from characteristic labels to spacetime. -/
def graph (X : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, X p)

/-- Characteristic spacing, the derivative with respect to the initial label. -/
def spacing (X : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ X p (0,1)

theorem graph_hasFDerivAt {X : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X p) :
    HasFDerivAt (graph X) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ X p)) p :=
  hasFDerivAt_fst.prodMk hX.hasFDerivAt

theorem spacing_differentiable {X : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : ContDiffAt ℝ 2 X p) : DifferentiableAt ℝ (spacing X) p :=
  ((hX.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
    (differentiableAt_const (0,1))

/-- Differentiating the characteristic equation in the label gives the
divergence factor used to transport the wave component. -/
theorem spacing_derivative {X b : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : ContDiffAt ℝ 2 X p) (hb : DifferentiableAt ℝ b (graph X p))
    (hflow : ∀ᶠ q in 𝓝 p, fderiv ℝ X q (1,0) = b (graph X q)) :
    fderiv ℝ (spacing X) p (1,0) = spacing X p * fderiv ℝ b (graph X p) (0,1) := by
  have h := (hX.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hpartial (v w : ℝ × ℝ) :
      fderiv ℝ (fun q => fderiv ℝ X q v) p w = fderiv ℝ (fderiv ℝ X) p w v := by
    simpa using DFunLike.congr_fun (h.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv w
  have htime : (fun q => fderiv ℝ X q (1,0)) =ᶠ[𝓝 p] b ∘ graph X := hflow
  have hchain := hb.hasFDerivAt.comp p (graph_hasFDerivAt (hX.differentiableAt (by decide)))
  unfold spacing
  rw [hpartial, hX.isSymmSndFDerivAt (by simp) (1,0) (0,1), ← hpartial, htime.fderiv_eq,
    hchain.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  change fderiv ℝ b (graph X p) (0, fderiv ℝ X p (0,1)) = _
  rw [show ((0, fderiv ℝ X p (0,1)) : ℝ × ℝ) = fderiv ℝ X p (0,1) • ((0,1) : ℝ × ℝ)
      by ext <;> simp, map_smul, smul_eq_mul]

/-- Pull a divergence back to a characteristic graph. This identity is written
without division by the spacing and does not assume that it is positive. -/
theorem weighted_transport {X b w : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : ContDiffAt ℝ 2 X p) (hb : DifferentiableAt ℝ b (graph X p))
    (hw : DifferentiableAt ℝ w (graph X p))
    (hflow : ∀ᶠ q in 𝓝 p, fderiv ℝ X q (1,0) = b (graph X q)) :
    fderiv ℝ (fun q => spacing X q * w (graph X q)) p (1,0) =
      spacing X p * (fderiv ℝ w (graph X p) (1,0) +
        fderiv ℝ (fun q => b q * w q) (graph X p) (0,1)) := by
  have hchain := hw.hasFDerivAt.comp p (graph_hasFDerivAt (hX.differentiableAt (by decide)))
  have hprod := (spacing_differentiable hX).hasFDerivAt.mul hchain
  change fderiv ℝ (fun q => spacing X q * (w ∘ graph X) q) p (1,0) = _
  rw [hprod.fderiv, (hb.hasFDerivAt.mul hw.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, Function.comp_apply,
    spacing_derivative hX hb hflow, hflow.self_of_nhds]
  have hv : (((ContinuousLinearMap.fst ℝ ℝ ℝ) (1,0), b (graph X p)) : ℝ × ℝ) =
      (1,0) + b (graph X p) • ((0,1) : ℝ × ℝ) := by
    change ((1, b (graph X p)) : ℝ × ℝ) = _
    ext <;> simp
  rw [hv, map_add, map_smul, smul_eq_mul]
  ring

/-- Keep the other families, with a zero in the slot of the principal wave. -/
def others (i : ι) (w : ι → ℝ) (j : ι) : ℝ := if j = i then 0 else w j

/-- Split interactions into those containing the principal family and the
remaining pairs. The whole first sum is linear in the remaining components. -/
theorem split_pairs (i : ι) (w : ι → ℝ) (a : ι → ι → ℝ)
    (ha : ∀ j k, a j k = a k j) :
    (∑ j, ∑ k with j < k, a j k * w j * w k) =
      w i * (∑ k, a i k * others i w k) +
        ∑ j, ∑ k with j < k, a j k * others i w j * others i w k := by
  let b := fun j k => if j = i then w i * (a i k * others i w k) else 0
  have hb : ∀ j, b j j = 0 := by
    intro j
    by_cases h : j = i <;> simp [b, others, h]
  have heq : (∑ j, ∑ k, b j k) = w i * (∑ k, a i k * others i w k) := by
    rw [Finset.sum_eq_single i]
    · simp [b, Finset.mul_sum]
    · intro j _ hji
      simp [b, hji]
    · simp
  rw [← heq, sum_pairs b hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hjk : j ≠ k := ne_of_lt (Finset.mem_filter.mp hk).2
  by_cases hj : j = i
  · subst j
    simp [b, others, hjk.symm, mul_assoc, mul_comm, mul_left_comm]
  by_cases hk' : k = i
  · subst k
    rw [ha j i]
    simp [b, others, hj, mul_assoc, mul_comm, mul_left_comm]
  simp [b, others, hj, hk']

/-- The entry multiplying a product of two wave components. -/
def coefficient (ℓ : E → E →L[ℝ] ℝ) (u : E) (r : ι → E) (c : ι → ℝ) (j k : ι) : ℝ :=
  (c k - c j) * exterior ℓ u (r j) (r k)

omit [Fintype ι] [LinearOrder ι] in
theorem coefficient_symm (ℓ : E → E →L[ℝ] ℝ) (u : E) (r : ι → E) (c : ι → ℝ) (j k : ι) :
    coefficient ℓ u r c j k = coefficient ℓ u r c k j := by
  unfold coefficient
  rw [exterior_swap ℓ u (r j) (r k)]
  ring

/-- The transport equation for the weighted wave amplitude in `ip:graph`.
The coefficient of the amplitude involves only the other families.
All terms independent of this amplitude carry a factor of the spacing. -/
theorem amplitude_equation
    {ℓ : E → E →L[ℝ] ℝ} {U : ℝ × ℝ → E} {p : ℝ × ℝ} {X : ℝ × ℝ → ℝ}
    {C : E → E →L[ℝ] E} {s : E → ℝ}
    (hX : ContDiffAt ℝ 2 X p)
    (hflow : ∀ᶠ q in 𝓝 p, fderiv ℝ X q (1,0) = s (U (graph X q)))
    (hU : ContDiffAt ℝ 2 U (graph X p)) (hℓ : DifferentiableAt ℝ ℓ (U (graph X p)))
    (hs : DifferentiableAt ℝ s (U (graph X p)))
    (hpde : ∀ᶠ q in 𝓝 (graph X p), fderiv ℝ U q (1,0) = -C (U q) (fderiv ℝ U q (0,1)))
    (hrow : ∀ᶠ q in 𝓝 (graph X p), ∀ z, ℓ (U q) (C (U q) z) = s (U q) * ℓ (U q) z)
    (i : ι) (r : ι → E) (c w : ι → ℝ)
    (hz : fderiv ℝ U (graph X p) (0,1) = ∑ j, w j • r j)
    (he : ∀ j, C (U (graph X p)) (r j) = c j • r j)
    (hi : w i = component ℓ U (0,1) (graph X p)) :
    let a := coefficient ℓ (U (graph X p)) r c
    let v := fun q => spacing X q * component ℓ U (0,1) (graph X q)
    fderiv ℝ v p (1,0) = v p * (∑ k, a i k * others i w k) +
      spacing X p * ∑ j, ∑ k with j < k, a j k * others i w j * others i w k := by
  have hb := hs.comp (graph X p) (hU.differentiableAt (by decide))
  have h := weighted_transport hX hb (component_differentiable hU hℓ (0,1)) hflow
  simp only [Function.comp_apply] at h
  rw [conservation_pairs hU hℓ hpde hrow r c w hz he] at h
  refine h.trans ?_
  dsimp only
  rw [← hi, mul_assoc (spacing X p) (w i), ← mul_add]
  exact congrArg (spacing X p * ·) (split_pairs i w _ (coefficient_symm ℓ _ r c))

/-- Both coordinate derivatives of a field pulled back to the graph. -/
theorem graph_derivatives {X : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {f : ℝ × ℝ → E}
    (hX : DifferentiableAt ℝ X p) (hf : DifferentiableAt ℝ f (graph X p)) :
    fderiv ℝ (f ∘ graph X) p (1,0) =
      fderiv ℝ f (graph X p) (1,0) + fderiv ℝ X p (1,0) • fderiv ℝ f (graph X p) (0,1) ∧
    fderiv ℝ (f ∘ graph X) p (0,1) =
      spacing X p • fderiv ℝ f (graph X p) (0,1) := by
  rw [(hf.hasFDerivAt.comp p (graph_hasFDerivAt hX)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  change fderiv ℝ f (graph X p) (1, fderiv ℝ X p (1,0)) = _ ∧
    fderiv ℝ f (graph X p) (0, spacing X p) = _
  rw [show ((1, fderiv ℝ X p (1,0)) : ℝ × ℝ) =
        (1,0) + fderiv ℝ X p (1,0) • ((0,1) : ℝ × ℝ) by ext <;> simp,
      show ((0, spacing X p) : ℝ × ℝ) = spacing X p • ((0,1) : ℝ × ℝ) by ext <;> simp,
      map_add, map_smul, map_smul]
  exact ⟨rfl, rfl⟩

theorem split_linear (i : ι) (w : ι → ℝ) (r : ι → E) :
    (∑ j, w j • r j) = w i • r i + ∑ j, others i w j • r j := by
  have hh : (∑ j, if j = i then w j • r j else 0) = w i • r i := by simp
  rw [← hh, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [others, h]

/-- The pulled back state has no principal-wave contribution to its time
derivative. Its label derivative only contains that wave through its amplitude. -/
theorem state_equations
    {U : ℝ × ℝ → E} {p : ℝ × ℝ} {X : ℝ × ℝ → ℝ}
    (hX : DifferentiableAt ℝ X p) (hU : DifferentiableAt ℝ U (graph X p))
    (C : E →L[ℝ] E) (i : ι) (r : ι → E) (c w : ι → ℝ)
    (hflow : fderiv ℝ X p (1,0) = c i)
    (hpde : fderiv ℝ U (graph X p) (1,0) = -C (fderiv ℝ U (graph X p) (0,1)))
    (hz : fderiv ℝ U (graph X p) (0,1) = ∑ j, w j • r j) (he : ∀ j, C (r j) = c j • r j) :
    fderiv ℝ (U ∘ graph X) p (1,0) = ∑ j, ((c i - c j) * others i w j) • r j ∧
    fderiv ℝ (U ∘ graph X) p (0,1) = (spacing X p * w i) • r i +
      spacing X p • ∑ j, others i w j • r j := by
  obtain ⟨ht, ha⟩ := graph_derivatives hX hU
  constructor
  · rw [ht, hflow, hpde, hz, neg_add_eq_sub, map_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, he, smul_smul, smul_smul]
    by_cases h : j = i
    · subst j
      simp [mul_comm]
    · simp only [others, if_neg h, sub_mul, sub_smul, mul_comm (c j)]
  · rw [ha, hz, split_linear i w r, smul_add, smul_smul]

/-- The spatial derivative of the speed split into the principal and the
other characteristic components. -/
theorem speed_derivative
    {U : ℝ × ℝ → E} {q : ℝ × ℝ} {s : E → ℝ}
    (hU : DifferentiableAt ℝ U q) (hs : DifferentiableAt ℝ s (U q))
    (i : ι) (r : ι → E) (w : ι → ℝ)
    (hz : fderiv ℝ U q (0,1) = ∑ j, w j • r j) :
    fderiv ℝ (s ∘ U) q (0,1) = fderiv ℝ s (U q) (r i) * w i +
      ∑ j, fderiv ℝ s (U q) (r j) * others i w j := by
  rw [(hs.hasFDerivAt.comp q hU.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, hz, split_linear i w r, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- The equation for the spacing in `ip:graph`. -/
theorem spacing_equation
    {U : ℝ × ℝ → E} {p : ℝ × ℝ} {X : ℝ × ℝ → ℝ} {s : E → ℝ}
    (hX : ContDiffAt ℝ 2 X p)
    (hflow : ∀ᶠ q in 𝓝 p, fderiv ℝ X q (1,0) = s (U (graph X q)))
    (hU : DifferentiableAt ℝ U (graph X p)) (hs : DifferentiableAt ℝ s (U (graph X p)))
    (i : ι) (r : ι → E) (w : ι → ℝ)
    (hz : fderiv ℝ U (graph X p) (0,1) = ∑ j, w j • r j) :
    fderiv ℝ (spacing X) p (1,0) =
      fderiv ℝ s (U (graph X p)) (r i) * (spacing X p * w i) +
      spacing X p * ∑ j, fderiv ℝ s (U (graph X p)) (r j) * others i w j := by
  rw [spacing_derivative hX (hs.comp (graph X p) hU) hflow, speed_derivative hU hs i r w hz]
  ring

/-- Pull a transport equation of speed `b` back by a graph of a possibly
different family. Multiplication by the spacing avoids division. -/
theorem transverse_transport {X b w : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hX : DifferentiableAt ℝ X p) (hb : DifferentiableAt ℝ b (graph X p))
    (hw : DifferentiableAt ℝ w (graph X p)) :
    spacing X p * fderiv ℝ (w ∘ graph X) p (1,0) +
      (b (graph X p) - fderiv ℝ X p (1,0)) * fderiv ℝ (w ∘ graph X) p (0,1) =
      spacing X p * (fderiv ℝ w (graph X p) (1,0) +
        fderiv ℝ (fun q => b q * w q) (graph X p) (0,1) -
        fderiv ℝ b (graph X p) (0,1) * w (graph X p)) := by
  obtain ⟨ht, ha⟩ := graph_derivatives hX hw
  rw [ht, ha, (hb.hasFDerivAt.mul hw.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The last equation of `ip:graph`. Here `ℓ` is the row of family `j ≠ i`.
The advective correction cannot produce a square of the principal wave. -/
theorem other_equation
    {ℓ : E → E →L[ℝ] ℝ} {U : ℝ × ℝ → E} {p : ℝ × ℝ} {X : ℝ × ℝ → ℝ}
    {C : E → E →L[ℝ] E} {s : E → ℝ}
    (hX : DifferentiableAt ℝ X p)
    (hU : ContDiffAt ℝ 2 U (graph X p)) (hℓ : DifferentiableAt ℝ ℓ (U (graph X p)))
    (hs : DifferentiableAt ℝ s (U (graph X p)))
    (hpde : ∀ᶠ q in 𝓝 (graph X p), fderiv ℝ U q (1,0) = -C (U q) (fderiv ℝ U q (0,1)))
    (hrow : ∀ᶠ q in 𝓝 (graph X p), ∀ z, ℓ (U q) (C (U q) z) = s (U q) * ℓ (U q) z)
    (i j : ι) (hji : j ≠ i) (r : ι → E) (c w : ι → ℝ)
    (hflow : fderiv ℝ X p (1,0) = c i)
    (hc : s (U (graph X p)) = c j)
    (hz : fderiv ℝ U (graph X p) (0,1) = ∑ k, w k • r k)
    (he : ∀ k, C (U (graph X p)) (r k) = c k • r k)
    (hj : w j = component ℓ U (0,1) (graph X p)) :
    let a := coefficient ℓ (U (graph X p)) r c
    let d := fun k => fderiv ℝ s (U (graph X p)) (r k)
    let W := others i w
    let Wj := component ℓ U (0,1) ∘ graph X
    spacing X p * fderiv ℝ Wj p (1,0) + (c j - c i) * fderiv ℝ Wj p (0,1) =
      (spacing X p * w i) * ((∑ k, a i k * W k) - d i * W j) +
      spacing X p * ((∑ k, ∑ l with k < l, a k l * W k * W l) -
        (∑ k, d k * W k) * W j) := by
  have hu := hU.differentiableAt (by decide)
  have h := transverse_transport hX (hs.comp (graph X p) hu) (component_differentiable hU hℓ (0,1))
  rw [speed_derivative hu hs i r w hz] at h
  simp only [Function.comp_apply] at h
  rw [hflow, hc, conservation_pairs hU hℓ hpde hrow r c w hz he] at h
  refine h.trans ?_
  dsimp only
  let a := coefficient ℓ (U (graph X p)) r c
  have ha := split_pairs i w a (coefficient_symm ℓ _ r c)
  unfold a coefficient at ha
  rw [ha, ← hj, show others i w j = w j by simp [others, hji]]
  unfold coefficient
  ring

end
end MHDFourCusp.Interaction

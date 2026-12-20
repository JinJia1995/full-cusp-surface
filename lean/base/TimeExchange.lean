import GraphCompression

/-!
# Replacing a time derivative in the transverse columns

The potential for the pair of columns is (U, Φ − ψ). The plane has
V = W = 0, hence the state component of its value equation vanishes.
This allows the shifted derivative to act on the difference of the
two right hand sides without prescribing any transverse derivative
of the reference state U₀.
-/
namespace Cusp.StripNorm
open Chain Frame Filter
open scoped ContDiff Topology

variable {κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {α : List κ}

/-- Move one occurrence to the outside, leaving the other letters in
their original order. This works for vector valued functions. -/
theorem mixed_remove [DecidableEq κ] (e : κ → D) (ht : t ∈ α)
    {f : D → E} (hf : ContDiff ℝ ∞ f) :
    mixed e α f = directional e t (mixed e (α.erase t) f) := by
  induction α generalizing f with
  | nil => simp at ht
  | cons j β ih =>
    by_cases hj : j = t
    · subst j
      rw [List.erase_cons_head, mixed_cons, ValueRate.commute e t β hf]
    · rw [List.erase_cons_tail (not_beq_of_ne hj), mixed_cons, mixed_cons]
      exact ih ((List.mem_cons.mp ht).resolve_left (Ne.symm hj)) (Composition.smooth e [j] hf)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {y : ι → κ} {q r : D → Q ι E} {φ ψ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

theorem plane_state_rhs (b : Normal.Symbols ι E) {z : Q ι E} (hz : H ι E z = 0) :
    (ValueRate.rhs b z).1 = 0 := by
  have hv : z.2.2.1 = 0 := congrArg Prod.fst hz
  have hw : z.2.2.2 = 0 := congrArg Prod.snd hz
  simp [ValueRate.rhs, FromGraph.Compatible.flux, Normal.Symbols.coeff,
    Normal.Symbols.model, hv, hw]

omit [DecidableEq ι] in
theorem potential_direction (e : κ → D) (k : κ) (z : D)
    (hq : ContDiff ℝ ∞ q) (hφ : ContDiff ℝ ∞ φ) (hp : ContDiff ℝ ∞ ψ) :
    directional e k (ValueRate.values q (φ-ψ)) z =
      (mixed e [k] (fun v => (q v).1) z, mixed e [k] φ z - mixed e [k] ψ z) := by
  have hd := ((contDiff_infty_iff_fderiv.mp hq.fst).1 z).hasFDerivAt.prodMk
    (((contDiff_infty_iff_fderiv.mp hφ).1 z).hasFDerivAt.sub
      ((contDiff_infty_iff_fderiv.mp hp).1 z).hasFDerivAt)
  exact DFunLike.congr_fun hd.fderiv (e k)

theorem AtPoint.potential_rate (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hr : ValueRate.Equations e t b r ψ x) (hp : ContDiff ℝ ∞ ψ) :
    directional e t (ValueRate.values q (φ-ψ)) =ᶠ[𝓝 x]
      (ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r) := by
  have hq := ValueRate.equations_of_evolution h.evolution
  filter_upwards [hq.state_t, hq.phi_t, hr.phi_t, h.chart.plane] with z hu hf hg hz
  rw [potential_direction e t z h.graph h.position hp, hu, hf, hg]
  apply Prod.ext
  · rw [Pi.sub_apply, Prod.fst_sub, Function.comp_apply, Function.comp_apply,
      plane_state_rhs b hz.1, sub_zero]
    rfl
  · rfl

/-- The two differentiated columns use the same shift and exactly the
same right hand sides as the value equations. -/
theorem AtPoint.time_exchange [DecidableEq κ] (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hr : ValueRate.Equations e t b r ψ x) (hp : ContDiff ℝ ∞ ψ)
    (hψ : ∀ i, mixed e [y i] ψ =ᶠ[𝓝 x] fun z => (r z).2.1.2 i)
    (ht : t ∈ α) (i : ι) :
    ((column (mixed e α (q-r) x)).w i, (column (mixed e α (q-r) x)).k i) =
      mixed e (Exchange.shift t (y i) α) ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) x := by
  let W := (ContinuousLinearMap.proj i : (ι → E) →L[ℝ] E).comp
    ((ContinuousLinearMap.snd ℝ E (ι → E)).comp (H ι E))
  let K := (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E))
  let P := W.prod K
  let f := ValueRate.values q (φ-ψ)
  have hf : ContDiff ℝ ∞ f := ValueRate.values_smooth h.graph (h.position.sub hp)
  have he : P ∘ (q-r) =ᶠ[𝓝 x] directional e (y i) f := by
    filter_upwards [h.chart.state_y i, h.chart.phi_y i, hψ i, h.chart.plane]
      with z hu hφ hψz hz
    have hw : (r z).2.2.2 i = 0 := congrFun (congrArg Prod.snd hz.1) i
    change ((q z).2.2.2 i - (r z).2.2.2 i, (q z).2.1.2 i - (r z).2.1.2 i) =
      directional e (y i) (ValueRate.values q (φ-ψ)) z
    rw [potential_direction e (y i) z h.graph h.position hp, hu, hφ, hψz, hw, sub_zero]
  change P (mixed e α (q-r) x) = _
  rw [← ValuePair.project e α (u := q-r) (h.graph.sub h.ref) P x,
    (Germ.mixed_eventuallyEq e α he).eq_of_nhds,
    mixed_remove e ht (f := directional e (y i) f) (Composition.smooth e [y i] hf)]
  change directional e t (mixed e (Exchange.shift t (y i) α) f) x = _
  rw [ValueRate.commute e t (Exchange.shift t (y i) α) hf]
  exact (Germ.mixed_eventuallyEq e (Exchange.shift t (y i) α)
    (h.potential_rate hr hp)).eq_of_nhds

end Cusp.StripNorm

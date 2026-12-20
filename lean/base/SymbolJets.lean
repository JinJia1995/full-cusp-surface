import Coefficients
import Jets

/-!
# The derivatives of the primitive symbols along the graph

At fixed U the unshifted longitudinal matrix is constant as K varies.
We differentiate the defining identity for M on this slice. The linear
part in K supplies Dᵢ, and the derivative of the speed supplies dᵢ I.
The graph projection then adds the state derivative M_U and discards
the spacing and the two differentiated state fields.
-/
namespace Cusp.Normal.Symbols
open Filter Frame
open scoped Topology
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Only the germ at the current slope is used. The value A can depend
on the state, with no separate differentiability assumption on A. -/
def ShiftedAt (s : Symbols ι E) (z : Q ι E) : Prop :=
  ∃ A : E →L[ℝ] E, ∀ᶠ k in 𝓝 (G ι E z).2,
    s.M (z.1,k) = A - (∑ i, k i • s.D i z.1) - s.Λ (z.1,k) • ContinuousLinearMap.id ℝ E

variable {s : Symbols ι E} {z : Q ι E}

/-- Differentiate M at fixed U before resolving the speed variation
into scalar components. -/
theorem RegularAt.slope_derivative (h : s.RegularAt z) (hm : s.ShiftedAt z) (k : ι → ℝ) :
    fderiv ℝ s.M (uk z) (0,k) =
      -(∑ i, k i • s.D i z.1) - fderiv ℝ s.Λ (uk z) (0,k) • ContinuousLinearMap.id ℝ E := by
  obtain ⟨A,hA⟩ := hm
  let P : ι → (ι → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let B : (ι → ℝ) →L[ℝ] E →L[ℝ] E := ∑ i, (P i).smulRight (s.D i z.1)
  have hB (v : ι → ℝ) : B v = ∑ i, v i • s.D i z.1 := by
    unfold B
    rw [ContinuousLinearMap.sum_apply]
    rfl
  let K := (G ι E z).2
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 K
  have hΛ := (h.Λ.differentiableAt (by simp)).hasFDerivAt.comp K hi
  have hM := (h.M.differentiableAt (by simp)).hasFDerivAt.comp K hi
  have he : (s.M ∘ (fun v : ι → ℝ => (z.1,v))) =ᶠ[𝓝 K]
      (fun v => A - B v - s.Λ (z.1,v) • ContinuousLinearMap.id ℝ E) := by
    filter_upwards [hA] with v hv
    rw [Function.comp_apply, hB]
    exact hv
  have hd := ((B.hasFDerivAt.const_sub A).sub
    (hΛ.smul_const (ContinuousLinearMap.id ℝ E))).congr_of_eventuallyEq he
  have eq := DFunLike.congr_fun (hM.unique hd) k
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply, hB] at eq
  exact eq

variable [DecidableEq ι]

/-- Expand a slope variation in the same coordinates that define dᵢ. -/
theorem speed_slope (s : Symbols ι E) (z : Q ι E) (k : ι → ℝ) :
    fderiv ℝ s.Λ (uk z) (0,k) = ∑ i, k i * (s.coeff z).d i := by
  let L := (fderiv ℝ s.Λ (uk z)).comp (ContinuousLinearMap.inr ℝ E (ι → ℝ))
  have hk : k = ∑ i, k i • (Pi.single i 1 : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = L (∑ i, k i • (Pi.single i 1 : ι → ℝ)) := congrArg L hk
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => L.map_smul (k i) (Pi.single i 1)

theorem RegularAt.matrix_slope (h : s.RegularAt z) (hm : s.ShiftedAt z) (k : ι → ℝ) :
    fderiv ℝ s.M (uk z) (0,k) = -(∑ i, k i • (s.coeff z).C i) := by
  rw [h.slope_derivative hm, speed_slope, Finset.sum_smul, sub_eq_add_neg, ← neg_add]
  simp only [Column.Coeff.C, smul_add, smul_smul, Finset.sum_add_distrib]
  rfl

/-- The full graph variation is projected onto its U and K coordinates. -/
theorem RegularAt.matrix_rule (h : s.RegularAt z) (hm : s.ShiftedAt z) (w : Q ι E) :
    fderiv ℝ (fun p => (s.coeff p).M) z w =
      (s.model z).MU w.1 - ∑ j, (G ι E w).2 j • (s.coeff z).C j := by
  let L : Q ι E →L[ℝ] E × (ι → ℝ) :=
    (ContinuousLinearMap.fst ℝ E (Geometry ι × State ι E)).prod
      ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E))
  have hd : HasFDerivAt (fun p => (s.coeff p).M) ((fderiv ℝ s.M (uk z)).comp L) z :=
    (h.M.differentiableAt (by simp)).hasFDerivAt.comp z L.hasFDerivAt
  have he : L w = (w.1,0) + (0,(G ι E w).2) := by
    change (w.1,(G ι E w).2) = _
    simp
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, he, map_add, h.matrix_slope hm,
    model_MU, sub_eq_add_neg]

theorem RegularAt.transport_rule (h : s.RegularAt z) (i : ι) (w : Q ι E) :
    fderiv ℝ (fun p => (s.coeff p).D i) z w = (s.model z).DU i w.1 := by
  let L := ContinuousLinearMap.fst ℝ E (Geometry ι × State ι E)
  have hd : HasFDerivAt (fun p => (s.coeff p).D i) ((fderiv ℝ (s.D i) z.1).comp L) z :=
    ((h.D i).differentiableAt (by simp)).hasFDerivAt.comp z L.hasFDerivAt
  rw [hd.fderiv]
  rfl

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {y : ι → κ} {u v : D → Q ι E} {x : D}

/-- Supply the transverse chain rules from the original coefficient
functions and the two graph identities at the reference and actual state. -/
theorem RegularAt.inputs (h : s.RegularAt (u x)) (hM : s.ShiftedAt (u x))
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (plane : ∀ᶠ z in 𝓝 x, H ι E (v z) = 0 ∧ (G ι E (v z)).2 = 0)
    (transverse : ∀ i, (Chain.mixed e [y i] u x).1 = (H ι E (u x)).2 i) :
    FromGraph.Inputs e y s.coeff s.model u v x where
  graph := hu
  reference := hv
  plane := plane
  transverse := transverse
  matrix := h.smooth.M.differentiableAt (by simp)
  matrix_rule := h.matrix_rule hM
  transport i := (h.smooth.D i).differentiableAt (by simp)
  transport_rule := h.transport_rule
  fields := Eventually.of_forall fun _ => ⟨rfl,rfl⟩
  label := Eventually.of_forall fun _ => rfl
  speed := Eventually.of_forall fun _ => rfl

end
end Cusp.Normal.Symbols

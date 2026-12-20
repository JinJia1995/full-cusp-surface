import Cell
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.Jacobian
import EntryChart
import EntryTransfer

/-!
# Jacobian for a change of label

Only the label row of the identity matrix changes. Cramer's formula
for the transpose of the identity then gives the diagonal label entry.
-/
namespace Cusp.Entry
open Strip

theorem label_det {n : ℕ} (k : Fin (n+1)) (A : Point n →L[ℝ] Point n)
    (h : ∀ (z : Point n) i, i ≠ k → A z i = z i) :
    A.toLinearMap.det = A (Pi.single k 1) k := by
  let row := fun j => A (Pi.single j 1) k
  have hM : LinearMap.toMatrix' A.toLinearMap =
      Matrix.updateRow (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) k row := by
    ext i j
    by_cases hi : i = k
    · subst i
      rw [Matrix.updateRow_self]
      rfl
    · rw [Matrix.updateRow_ne hi, LinearMap.toMatrix'_apply, Matrix.one_apply]
      exact h _ i hi
  rw [← LinearMap.det_toMatrix', hM, ← Matrix.cramer_transpose_apply,
    Matrix.transpose_one, Matrix.cramer_one]
  rfl

end Cusp.Entry

/-!
# Changing variables on a measurable part of a closed cell

The change of variables is applied only to the image of the selected
set under the inclusion. A lower bound on the absolute determinant
controls the integral in label coordinates by its physical counterpart.
-/
namespace Cusp.Entry
open Strip MeasureTheory Set

theorem label_volume {n : ℕ} {lo up : Point n} {S : Set (Icc lo up)}
    {f : Point n → Point n} {f' : Point n → Point n →L[ℝ] Point n}
    {G : Point n → ℝ} {c : ℝ} (hS : MeasurableSet S) (hc : 0 < c)
    (hG : Continuous G) (h0 : ∀ z, 0 ≤ G z)
    (hf : ∀ z, HasFDerivAt f (f' z) z)
    (hi : InjOn f (Subtype.val '' S))
    (hd : ∀ z ∈ Subtype.val '' S, c ≤ |(f' z).toLinearMap.det|) :
    c * (∫ z in S, G (f z.val) ∂Cell.cellVolume lo up) ≤
      ∫ w in f '' (Subtype.val '' S), G w := by
  have he := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := lo) (b := up))
  have hs : MeasurableSet (Subtype.val '' S) := he.measurableSet_image.mpr hS
  have sub : Subtype.val '' S ⊆ Icc lo up := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  have hder (z) (_ : z ∈ Subtype.val '' S) :
      HasFDerivWithinAt f (f' z) (Subtype.val '' S) z := (hf z).hasFDerivWithinAt
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hint : IntegrableOn G (f '' (Subtype.val '' S)) volume :=
    (hG.continuousOn.integrableOn_compact (isCompact_Icc.image hcont)).mono_set (image_mono sub)
  have hdet := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hs hder hi G).mp hint
  unfold Cell.cellVolume
  rw [he.restrict_comap, integral_subtype_comap measurableSet_Icc (fun z => G (f z)),
    Measure.restrict_restrict measurableSet_Icc, inter_eq_right.mpr sub,
    integral_image_eq_integral_abs_det_fderiv_smul volume hs hder hi G, ← integral_const_mul]
  refine setIntegral_mono_on
    (((continuous_const (y := c)).mul (hG.comp hcont)).integrableOn_Icc.mono_set sub)
    hdet hs ?_
  intro z hz
  exact mul_le_mul (hd z hz) le_rfl (h0 _) (hc.le.trans (hd z hz))

end Cusp.Entry

/-!
# A slice of a labelled graph

In spatial coordinates the graph changes one component. A left inverse
on the region of comparison follows from the physical label identity,
even if that region is disconnected.
-/
namespace Cusp.Entry
open FromGraph Frame Set Chain Strip
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {ι κ E D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {a t : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E} {U : D → E}
  {q r : D → Q ι E} {Φ : D → ℝ}
  {k : Fin (n+1)} {o : D} {L : Point n →L[ℝ] D}

def sliceMap (k : Fin (n+1)) (o : D) (L : Point n →L[ℝ] D)
    (l : D →L[ℝ] ℝ) (Φ : D → ℝ) (z : Point n) : Point n :=
  z + (Φ (o + L z) - l (o + L z)) • (Pi.single k 1 : Point n)

theorem slice_graph (hL : L (Pi.single k 1) = e a) (z : Point n) :
    o + L (sliceMap k o L l Φ z) = graphMap e a l Φ (o + L z) := by
  rw [sliceMap, map_add, map_smul, hL, ← add_assoc]
  rfl

theorem slice_smooth (k : Fin (n+1)) (o : D) (L : Point n →L[ℝ] D)
    (l : D →L[ℝ] ℝ) (h : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (sliceMap k o L l Φ) := by
  have hX : ContDiff ℝ ∞ (fun z => o + L z) := contDiff_const.add L.contDiff
  exact contDiff_id.add (((h.comp hX).sub (l.contDiff.comp hX)).smul (contDiff_const (c := (Pi.single k 1 : Point n))))

theorem slice_rate (hΦ : ContDiff ℝ ∞ Φ) (z : Point n) (v : Point n) :
    fderiv ℝ (sliceMap k o L l Φ) z v =
      v + (fderiv ℝ Φ (o + L z) (L v) - l (L v)) • (Pi.single k 1 : Point n) := by
  have hX : HasFDerivAt (fun x => o + L x) L z := L.hasFDerivAt.const_add o
  have h := ((contDiff_infty_iff_fderiv.mp hΦ).1 (o + L z)).hasFDerivAt
  exact DFunLike.congr_fun ((hasFDerivAt_id z).add
    (((h.sub l.hasFDerivAt).comp z hX).smul_const (Pi.single k 1 : Point n))).fderiv v

variable [Fintype ι]

theorem slice_inj {S : Set (Point n)} (hL : L (Pi.single k 1) = e a)
    (act : ∀ z ∈ S, ChartData e t a y b q r Φ l U A U₀ (o + L z)) :
    InjOn (sliceMap k o L l Φ) S := by
  let g := fun w : Point n => w - (l (o + L w) - b.ℓ (U (o + L w) - U₀)) • (Pi.single k 1 : Point n)
  have inv : LeftInvOn g (sliceMap k o L l Φ) S := by
    intro z hz
    have c := act z hz
    have h : (q (o + L z)).1 = U (graphMap e a l Φ (o + L z)) := c.physical.pull.eq_of_nhds
    have id : l (graphMap e a l Φ (o + L z)) = Φ (o + L z) := by
      rw [graphMap, map_add, map_smul, c.physical.label, smul_eq_mul, mul_one]
      ring
    dsimp only [g]
    rw [slice_graph hL, id, ← h, c.label.self_of_nhds, sliceMap, add_sub_cancel_right]
  exact inv.injOn

theorem slice_jacobian (hL : L (Pi.single k 1) = e a)
    (hΦ : ContDiff ℝ ∞ Φ) {z : Point n}
    (act : ChartData e t a y b q r Φ l U A U₀ (o + L z)) :
    (fderiv ℝ (sliceMap k o L l Φ) z).toLinearMap.det = (q (o + L z)).2.1.1 := by
  have ht (v : Point n) (i) (hi : i ≠ k) :
      fderiv ℝ (sliceMap k o L l Φ) z v i = v i := by
    rw [slice_rate hΦ, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, add_zero]
  rw [label_det k _ ht]
  have ha : fderiv ℝ Φ (o + L z) (e a) = (q (o + L z)).2.1.1 := act.phi_a.eq_of_nhds
  rw [slice_rate hΦ, hL, ha, act.physical.label, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one]
  ring

theorem reciprocal_margin {x : D} {M : ℝ}
    (act : ChartData e t a y b q r Φ l U A U₀ x)
    (hΦ : ContDiff ℝ ∞ Φ) (hu : ContDiff ℝ ∞ U)
    (low : ‖mixed e [a] U (graphMap e a l Φ x)‖ ≤ M) :
    (1 + ‖b.ℓ‖ * |M|)⁻¹ ≤ |(q x).2.1.1| := by
  have bound := (b.ℓ.le_opNorm (mixed e [a] U (graphMap e a l Φ x))).trans
    (mul_le_mul_of_nonneg_left (low.trans (le_abs_self _)) (norm_nonneg _))
  rw [Real.norm_eq_abs] at bound
  have eq : (q x).2.1.1 * b.ℓ (mixed e [a] U (graphMap e a l Φ x)) = 1 :=
    (act.entry_reciprocal hΦ hu).self_of_nhds
  rw [← one_div, div_le_iff₀ (by positivity : 0 < 1 + ‖b.ℓ‖ * |M|)]
  have he := congrArg abs eq
  rw [abs_mul, abs_one] at he
  exact he.ge.trans (mul_le_mul_of_nonneg_left
    (bound.trans (le_add_of_nonneg_left zero_le_one)) (abs_nonneg _))

end
end Cusp.Entry

/-!
# Physical spatial energy on each regular comparison region

Only the bound on the first physical derivative enters the change
of variables. The coefficient is uniform in the comparison family.
-/
namespace Cusp.Entry
open FromGraph Frame Set Chain Strip StripNorm MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {I D : Type*} {ι κ E : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {K N : ℕ} {n : ℕ} {lo up : Point n}
  {u v : I → D → E} {φ ψ : I → D → ℝ} {q r : I → D → Q ι E}

/-- Both the integrand and the volume form are in physical coordinates. -/
def physicalMass (e : κ → D) (t : κ) (N : ℕ) (k : Fin (n+1)) (o : D)
    (L : Point n →L[ℝ] D) (l : D →L[ℝ] ℝ) (S : Set (Icc lo up))
    (Φ : D → ℝ) (U V : D → E) : ℝ :=
  ∫ w in sliceMap k o L l Φ '' (Subtype.val '' S), spatialDensity e t N U V (o + L w)

namespace RegularPair
variable (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
include w

set_option maxHeartbeats 1800000 in
theorem physical_energy
    (low : ∀ α : List κ, α.length ≤ K+1 → t ∉ α → ∀ i,
      ‖mixed e α (u i) (graphMap e a l (φ i) (x i))‖ ≤ w.L)
    (ref : ∀ α : List κ, α.length ≤ N+1 → t ∉ α → ∀ i,
      ‖mixed e α (v i) (graphMap e a l (φ i) (x i))‖ ≤ w.L)
    (X : ℝ → Icc lo up → D) (k : Fin (n+1)) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ s z, X s z = o s + L z.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (S : Set (Icc lo up))
      (U V : D → E) (Φ Ψ : D → ℝ) (Q₁ Q₀ : D → Q ι E),
      MeasurableSet S →
      (∀ z ∈ S, ∃ i, x i = X s z ∧ u i = U ∧ v i = V ∧ φ i = Φ ∧ ψ i = Ψ ∧
        q i = Q₁ ∧ r i = Q₀) →
      (∫ z in S, plain N e X (fun _ => Q₁-Q₀) (fun _ => Φ-Ψ) s z ∂Cell.cellVolume lo up) ≤
        C * physicalMass e t N k (o s) L l S Φ U V := by
  obtain ⟨C,hC,est⟩ := w.spatial_energy low ref (Cell.cellVolume lo up) X
  let j := (1 + ‖b.ℓ‖ * |w.L|)⁻¹
  have hj : 0 < j := by unfold j; positivity
  refine ⟨C/j,div_nonneg hC hj.le,?_⟩
  intro s S U V Φ Ψ Q₁ Q₀ hS cover
  rcases S.eq_empty_or_nonempty with h | hs
  · simp [h, physicalMass]
  have hX : Continuous (X s) := by
    rw [show X s = _ from funext (hx s)]
    exact continuous_const.add (L.continuous.comp continuous_subtype_val)
  refine (est s S U V Φ Ψ Q₁ Q₀ hX hS hs cover).trans ?_
  have act (z : Point n) (hz : z ∈ Subtype.val '' S) :
      ChartData e t a y b Q₁ Q₀ Φ l U A U₀ (o s + L z) := by
    obtain ⟨p,hp,rfl⟩ := hz
    obtain ⟨i,hi,hU,_,hΦ,_,hQ,hR⟩ := cover p hp
    rw [← hx, ← hi, ← hQ, ← hR, ← hΦ, ← hU]
    exact w.actual i
  have hlow (z : Point n) (hz : z ∈ Subtype.val '' S) :
      ‖mixed e [a] U (graphMap e a l Φ (o s + L z))‖ ≤ w.L := by
    obtain ⟨p,hp,rfl⟩ := hz
    obtain ⟨i,hi,hU,_,hΦ,_⟩ := cover p hp
    rw [← hx, ← hi, ← hΦ, ← hU]
    exact low [a] (by simp) (by simp [Ne.symm w.label]) i
  obtain ⟨p,hp⟩ := hs
  obtain ⟨i,_,hU,hV,hΦ,_⟩ := cover p hp
  have hu : ContDiff ℝ ∞ U := hU ▸ w.hu i
  have hv : ContDiff ℝ ∞ V := hV ▸ w.hv i
  have hf : ContDiff ℝ ∞ Φ := hΦ ▸ w.hφ i
  let f := sliceMap k (o s) L l Φ
  let G := fun z => spatialDensity e t N U V (o s + L z)
  have hX' : Continuous (fun z => o s + L z) := continuous_const.add L.continuous
  have hG : Continuous G := continuous_finset_sum _ (fun α _ =>
    ((((Composition.smooth e α hu).continuous.comp hX').sub
      ((Composition.smooth e α hv).continuous.comp hX')).norm.pow 2))
  have hd (z) (hz : z ∈ Subtype.val '' S) :
      j ≤ |(fderiv ℝ f z).toLinearMap.det| := by
    unfold f
    rw [slice_jacobian hL hf (act z hz)]
    exact reciprocal_margin (act z hz) hf hu (hlow z hz)
  have df := (contDiff_infty_iff_fderiv.mp (slice_smooth k (o s) L l hf)).1
  have vol := label_volume hS hj hG (fun _ => spatialDensity_nonneg _ _ _ _ _ _)
    (fun z => (df z).hasFDerivAt) (slice_inj hL act) hd
  have eq (z : Icc lo up) : G (f z.val) =
      spatialDensity e t N U V (graphMap e a l Φ (X s z)) := by
    dsimp only [G,f]
    rw [slice_graph hL, hx]
  change j * (∫ z in S, G (f z.val) ∂Cell.cellVolume lo up) ≤
    physicalMass e t N k (o s) L l S Φ U V at vol
  simp_rw [eq] at vol
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hj).mpr vol) hC

end RegularPair
end
end Cusp.Entry

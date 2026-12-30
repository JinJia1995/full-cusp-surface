import MHDFourCusp.CylinderSobolev
import SlabVolume

/-!
# A cylinder bound with one derivative in each direction

A graph whose time depends on the longitudinal coordinate contributes
a slope factor on the first longitudinal differentiation. To avoid
differentiating that slope, we take one trace in each direction. Each
trace uses the fundamental theorem of calculus on the squared norm.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace MixedTrace

/-- On an interval of length at least one, no inverse length is needed. -/
private theorem trace_line {a b c : ℝ} (hab : 1 ≤ b - a) (hc : c ∈ Icc a b)
    (g v : ℝ → State) (hg : Continuous g) (hv : Continuous v)
    (hd : ∀ t, HasDerivAt g (v t) t) :
    ‖g c‖^2 ≤ 2 * ∫ t in Icc a b, ‖g t‖^2 + ‖v t‖^2 := by
  let G (t : ℝ) := ‖g t‖^2 + ‖v t‖^2
  let H (t : ℝ) := 2 * ⟪g t, v t⟫
  have cG : Continuous G := (hg.norm.pow 2).add (hv.norm.pow 2)
  have cH : Continuous H := continuous_const.mul (hg.inner hv)
  have iG : IntegrableOn G (Icc a b) := cG.integrableOn_Icc
  have pos : ∀ t, 0 ≤ G t := fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have bound (t : ℝ) : ‖H t‖ ≤ G t := by
    unfold H
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    unfold G
    nlinarith only [abs_real_inner_le_norm (g t) (v t), sq_nonneg (‖g t‖ - ‖v t‖)]
  let A := ∫ t in Icc a b, G t
  have step (y : ℝ) (hy : y ∈ Icc a b) : ‖g c‖^2 - A ≤ G y := by
    have sub : uIoc y c ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hc)
    have diff : ‖g c‖^2 - ‖g y‖^2 ≤ A := by
      calc
        _ = ∫ t in y..c, H t := (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => (hd t).norm_sq) (cH.intervalIntegrable y c)).symm
        _ ≤ ‖∫ t in y..c, H t‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ ∫ t in uIoc y c, ‖H t‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ t in uIoc y c, G t := setIntegral_mono_on
          (cH.norm.integrableOn_Icc.mono_set sub) (iG.mono_set sub) measurableSet_uIoc
          (fun t _ => bound t)
        _ ≤ A := setIntegral_mono_set iG (ae_of_all _ pos) sub.eventuallyLE
    exact (sub_le_comm.mp diff).trans (le_add_of_nonneg_right (sq_nonneg _))
  have avg : (b - a) * (‖g c‖^2 - A) ≤ A := by
    have h := setIntegral_mono_on (continuous_const.integrableOn_Icc) iG measurableSet_Icc step
    rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (zero_le_one.trans hab),
      smul_eq_mul] at h
    exact h
  change ‖g c‖^2 ≤ 2 * A
  have hA : 0 ≤ A := integral_nonneg pos
  rcases le_total (‖g c‖^2 - A) 0 with h | h
  · linarith only [h, hA]
  · linarith only [avg, le_mul_of_one_le_left h hab]

open Cartesian (joinSpace joinSpace_zero joinSpace_succ)

private abbrev P (n : ℕ) := Fin n → ℝ
private def period (n : ℕ) : P n := fun _ => 2 * Real.pi
private abbrev box (n : ℕ) := Icc (0 : P n) (period n)

private def fix (n : ℕ) (c : ℝ) (y : P n) := joinSpace n (c,y)

private theorem fix_cont (n : ℕ) (c : ℝ) : Continuous (fix n c) := by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => simp only [fix, joinSpace_zero]; exact continuous_const
  | succ j => simp only [fix, joinSpace_succ]; exact continuous_apply _

private abbrev Mass {n : ℕ} (S : Set (P n)) (g : P n → State) (M : ℝ) :=
  IntegrableOn (fun u => ‖g u‖^2) S ∧ (∫ u in S, ‖g u‖^2) ≤ M

/-- Split off the first coordinate and restrict it to the prescribed interval. -/
private theorem mass_fubini {n : ℕ} {a b M : ℝ} {S : Set (P (n+1))}
    (sub : Icc a b ×ˢ box n ⊆ joinSpace n ⁻¹' S)
    {g : P (n+1) → State} (mass : Mass S g M) :
    IntegrableOn (fun y => ∫ t in Icc a b, ‖g (fix n t y)‖^2) (box n) ∧
      (∫ y in box n, ∫ t in Icc a b, ‖g (fix n t y)‖^2) ≤ M := by
  let F (u : P (n+1)) := ‖g u‖^2
  have pres : MeasurePreserving (joinSpace n) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have pre : IntegrableOn (F ∘ joinSpace n) (joinSpace n ⁻¹' S) :=
    (pres.integrableOn_comp_preimage (joinSpace n).measurableEmbedding).mpr mass.1
  have e := setIntegral_mono_set pre (ae_of_all _ (fun _ => sq_nonneg _)) sub.eventuallyLE
  simp only [Function.comp_apply] at e
  rw [pres.setIntegral_preimage_emb (joinSpace n).measurableEmbedding F] at e
  have localInt := pre.mono_set sub
  unfold IntegrableOn at localInt
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at localInt
  refine ⟨localInt.integral_prod_right, ?_⟩
  refine le_trans ?_ (e.trans mass.2)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (integral_prod_symm _ localInt).symm.le

/-- Integrate the line estimate over the remaining coordinates. The factor
four pays for two terms, each bounded by twice the original mass. -/
private theorem trace {n : ℕ} {a b c M : ℝ} {S : Set (P (n+1))}
    (hab : 1 ≤ b-a) (hc : c ∈ Icc a b)
    (sub : Icc a b ×ˢ box n ⊆ joinSpace n ⁻¹' S)
    (L : P (n+1) → Space) (hL : Continuous L) (i : Fin 3)
    (line : ∀ y t, HasDerivAt (fun r => L (fix n r y)) (spatialAxis i) t)
    {g : Space → State} (hg : ContDiff ℝ 1 g)
    (h0 : Mass S (g ∘ L) M)
    (h1 : Mass S (Chain.directional spatialAxis i g ∘ L) M) :
    Mass (box n) (g ∘ L ∘ fix n c) (4 * M) := by
  let v := Chain.directional spatialAxis i g
  have hv : Continuous v := (hg.continuous_fderiv le_rfl).clm_apply continuous_const
  obtain ⟨i0, b0⟩ := mass_fubini sub h0
  obtain ⟨i1, b1⟩ := mass_fubini sub h1
  have cont : Continuous (g ∘ L ∘ fix n c) := hg.continuous.comp (hL.comp (fix_cont n c))
  have int : IntegrableOn (fun y => ‖(g ∘ L ∘ fix n c) y‖^2) (box n) :=
    (cont.norm.pow 2).integrableOn_Icc
  refine ⟨int, ?_⟩
  unfold IntegrableOn at i0 i1 int
  have rhs := (i0.add i1).const_mul (2 : ℝ)
  refine (integral_mono int rhs ?_).trans ?_
  · intro y
    let w (r : ℝ) := L (fix n r y)
    have cw : Continuous w := continuous_iff_continuousAt.mpr
      fun t => (line y t).continuousAt
    have cg := hg.continuous.comp cw
    have cv := hv.comp cw
    have ht := trace_line hab hc (g ∘ w) (v ∘ w) cg cv
      (fun t => ((hg.differentiable le_rfl (w t)).hasFDerivAt.comp_hasDerivAt t (line y t)))
    rw [integral_add (cg.norm.pow 2).integrableOn_Icc (cv.norm.pow 2).integrableOn_Icc] at ht
    exact ht
  · rw [integral_const_mul, integral_add' i0 i1]
    linarith only [b0,b1]

private theorem rectangle (n : ℕ) :
    Icc 0 (2 * Real.pi) ×ˢ box n ⊆ joinSpace n ⁻¹' box (n+1) := by
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rw [joinSpace_zero]; exact ht.1
    | succ i => rw [joinSpace_succ]; exact hy.1 i
  · intro i
    cases i using Fin.cases with
    | zero => rw [joinSpace_zero]; exact ht.2
    | succ i => rw [joinSpace_succ]; exact hy.2 i

private theorem wide : 1 ≤ 2 * Real.pi - 0 := by linarith [Real.two_le_pi]

variable {M : ℝ} {f : Space → State}

private theorem longitudinal (c : ℝ) (h : ContDiff ℝ 1 f)
    (h0 : Mass cylinder f M) (h1 : Mass cylinder (Chain.directional spatialAxis 0 f) M) :
    Mass (box 2) (f ∘ fix 2 c) (4 * M) := by
  have sub : Icc c (c+1) ×ˢ box 2 ⊆ joinSpace 2 ⁻¹' cylinder := by
    rintro ⟨t,y⟩ ⟨_,hy⟩ i
    rw [joinSpace_succ]
    exact ⟨hy.1 i,hy.2 i⟩
  refine trace (by linarith) ⟨le_rfl,by linarith⟩ sub id continuous_id 0 ?_ h h0 h1
  intro y t
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa [fix, joinSpace_zero, spatialAxis] using hasDerivAt_id' t
  | succ i => simpa [fix, joinSpace_succ, spatialAxis] using hasDerivAt_const t (y i)

private theorem transverse_one (x c : ℝ) (hc : c ∈ Icc 0 (2 * Real.pi))
    (h : ContDiff ℝ 1 f) (h0 : Mass (box 2) (f ∘ fix 2 x) M)
    (h1 : Mass (box 2) (Chain.directional spatialAxis 1 f ∘ fix 2 x) M) :
    Mass (box 1) (f ∘ fix 2 x ∘ fix 1 c) (4 * M) := by
  refine trace wide hc (rectangle 1) (fix 2 x) (fix_cont 2 x) 1 ?_ h h0 h1
  intro y t
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa [fix, joinSpace_zero, spatialAxis] using hasDerivAt_const t x
  | succ i =>
    cases i using Fin.cases with
    | zero => simpa [fix, joinSpace_succ, joinSpace_zero, spatialAxis] using hasDerivAt_id' t
    | succ i => simpa [fix, joinSpace_succ, spatialAxis] using hasDerivAt_const t (y i)

private theorem transverse_two (x y c : ℝ) (hc : c ∈ Icc 0 (2 * Real.pi))
    (h : ContDiff ℝ 1 f) (h0 : Mass (box 1) (f ∘ fix 2 x ∘ fix 1 y) M)
    (h1 : Mass (box 1) (Chain.directional spatialAxis 2 f ∘ fix 2 x ∘ fix 1 y) M) :
    Mass (box 0) (f ∘ fix 2 x ∘ fix 1 y ∘ fix 0 c) (4 * M) := by
  refine trace wide hc (rectangle 0) (fix 2 x ∘ fix 1 y)
    ((fix_cont 2 x).comp (fix_cont 1 y)) 2 ?_ h h0 h1
  intro w t
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa [fix, joinSpace_zero, spatialAxis] using hasDerivAt_const t x
  | succ i =>
    cases i using Fin.cases with
    | zero => simpa [fix, joinSpace_succ, joinSpace_zero, spatialAxis] using hasDerivAt_const t y
    | succ i =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simpa [fix, joinSpace_succ, joinSpace_zero, spatialAxis] using hasDerivAt_id' t

/-- After all three traces the remaining box is a singleton of mass one. -/
private theorem last (z : Space)
    (h : Mass (box 0) (f ∘ fix 2 (z 0) ∘ fix 1 (z 1) ∘ fix 0 (z 2)) M) :
    ‖f z‖^2 ≤ M := by
  have eq : (f ∘ fix 2 (z 0) ∘ fix 1 (z 1) ∘ fix 0 (z 2)) = fun _ => f z := by
    funext y
    simp only [Function.comp_apply]
    apply congrArg f
    funext i
    cases i using Fin.cases with
    | zero => rw [fix, joinSpace_zero]
    | succ i =>
      rw [fix, joinSpace_succ]
      cases i using Fin.cases with
      | zero => simp only [fix, joinSpace_zero]; rfl
      | succ i =>
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp only [fix, joinSpace_succ, joinSpace_zero]
        rfl
  have ht := h.2
  rw [eq, setIntegral_const, Measure.real_def, Real.volume_Icc_pi] at ht
  simpa using ht

end MixedTrace

open MixedTrace in
/-- The eight derivatives indexed by subsets of the three coordinates
suffice. In particular each direction appears at most once. -/
theorem mixed_sobolev_eight {f : Space → State} {M : ℝ} (hf : ContDiff ℝ 3 f)
    (bound : ∀ α : List (Fin 3), α ∈ [[], [1], [2], [2,1]] →
      ∀ β ∈ [α, α ++ [0]], IntegrableOn (fun x => ‖cylinderJet β f x‖^2) cylinder ∧
        (∫ x in cylinder, ‖cylinderJet β f x‖^2) ≤ M) :
    ∀ z ∈ cylinder, ‖f z‖^2 ≤ 64 * M := by
  intro z hz
  have base : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have first (i : Fin 3) : ContDiff ℝ 2 (cylinderJet [i] f) :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have h1 : ContDiff ℝ 1 (cylinderJet [1] f) := (first 1).of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (cylinderJet [2] f) := (first 2).of_le (by norm_num)
  have h21 : ContDiff ℝ 1 (cylinderJet [2,1] f) :=
    ((first 2).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  -- The last letter is the outermost derivative, so remove 0 before 1 and 2.
  have A := MixedTrace.longitudinal (z 0) base (bound [] (by decide) [] (by decide))
    (bound [] (by decide) [0] (by decide))
  have B := MixedTrace.longitudinal (z 0) h1 (bound [1] (by decide) [1] (by decide))
    (bound [1] (by decide) [1,0] (by decide))
  have C := MixedTrace.longitudinal (z 0) h2 (bound [2] (by decide) [2] (by decide))
    (bound [2] (by decide) [2,0] (by decide))
  have D := MixedTrace.longitudinal (z 0) h21 (bound [2,1] (by decide) [2,1] (by decide))
    (bound [2,1] (by decide) [2,1,0] (by decide))
  have E := transverse_one (z 0) (z 1) (hz 0) base A B
  have F := transverse_one (z 0) (z 1) (hz 0) h2 C D
  have G := transverse_two (z 0) (z 1) (z 2) (hz 1) base E F
  exact (last z G).trans_eq (by ring)

/-- A transverse word of length at most two can be followed by one
longitudinal derivative. No second longitudinal derivative is needed. -/
theorem mixed_sobolev :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space → State) (M : ℝ), ContDiff ℝ 3 f →
      (∀ α : List (Fin 3), α.length ≤ 2 → 0 ∉ α → ∀ β ∈ [α, α ++ [0]],
        IntegrableOn (fun x => ‖cylinderJet β f x‖^2) cylinder ∧
          (∫ x in cylinder, ‖cylinderJet β f x‖^2) ≤ M) →
      ∀ z ∈ cylinder, ‖f z‖^2 ≤ C * M := by
  refine ⟨64, by norm_num, ?_⟩
  intro f M hf bound
  apply mixed_sobolev_eight hf
  intro α hα
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl | rfl <;> exact bound _ (by decide) (by decide)

end MHDFourCusp.MHD.CartesianEnergy

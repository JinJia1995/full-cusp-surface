import MHDFourCusp.LowerMatrixSeparation

/-!
# Choice of one constant for the metric, pencil and transverse fluxes

A compact range for the pressure variables may include the set J = 0.
All the maps used in the normal multiplier are smooth on this range.
Only the transverse derivatives of J require a separate estimate.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}

variable {K W : Set Q} {e : Eigen} {D S : ℝ}

private theorem finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : IsCompact K) (D : ℝ) {f : Q → E}
    (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) :
    ∀ᶠ C : ℝ in atTop, ∀ z ∈ K, ‖f z‖ ≤ C ∧ ‖fderiv ℝ f z‖ * D ≤ C := by
  obtain ⟨A,hA⟩ := StripNorm.FirstRange.entry hc D f hf
  filter_upwards [eventually_ge_atTop A] with C hC z hz
  exact ⟨(hA z hz).1.trans hC,(hA z hz).2.trans hC⟩

/-- First variations at the unscaled state will also serve when the
pressure label is divided by ε, provided the last two components of
the state are expressed in the corresponding units. -/
def fields (e : Eigen) (v : Point → Q) (cut : ℝ → ℝ) (ν : ℝ) : Fields where
  U z := (v z).1
  K z := (v z).2.1.2
  Λ z := e.speed (Normal.Symbols.uk (v z))
  J z := (v z).2.1.1
  σ z := ((symbols e).coeff (v z)).σ
  cut := cut
  ν := ν

structure UniformFirst (e : Eigen) (K : Set Q) (D S L : ℝ) : Prop where
  large : 1 ≤ L
  bound : ∀ {v : Point → Q} {x : Point} {cut : ℝ → ℝ} {ν : ℝ},
    DifferentiableAt ℝ v x → v x ∈ K → (∀ j, ‖gradient v x j‖ ≤ D) →
    (∀ i, |partialD (.y i) (fun y => (v y).2.1.1) x| ≤ S * Real.sqrt (v x).2.1.1) →
      CoefficientBounds (fields e v cut ν) x L

private theorem partial_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Point → Q} (h : DifferentiableAt ℝ v x) {f : Q → E} (hf : ContDiffAt ℝ ∞ f (v x))
    (hg : ∀ j, ‖gradient v x j‖ ≤ D) (hm : ‖fderiv ℝ f (v x)‖ * D ≤ L)
    (j : PressureEnergy.Dir) : ‖partialD j (f ∘ v) x‖ ≤ L := by
  have hd := hf.differentiableAt (by simp)
  rw [PressureEnergy.partial_eq (hd.comp x h),fderiv_comp x hd h,
    ContinuousLinearMap.comp_apply,vec_eq]
  exact ((fderiv ℝ f (v x)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)).trans hm)

structure First (e : Eigen) (K : Set Q) (D S L : ℝ) : Prop where
  large : 1 ≤ L
  bound : ∀ {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν : ℝ}, q.e = e →
    Smooth q x → state q x ∈ K → (∀ j, ‖gradient (state q) x j‖ ≤ D) →
    (∀ i, |partialD (.y i) q.J x| ≤ S * Real.sqrt (q.J x)) →
      CoefficientBounds (graph q cut ν).fields x L

private def rangeBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set Q) (D L : ℝ) (f : Q → E) := ∀ z ∈ K, ‖f z‖ ≤ L ∧ ‖fderiv ℝ f z‖ * D ≤ L

theorem uniform_first (r : NormalRows.Region (symbols e) K W) (hu : ∀ z ∈ K, z.1 ∈ Ω) (D S : ℝ) :
    ∃ L, UniformFirst e K D S L := by
  let a := (symbols e).coeff
  let B (z : Q) := (Top.form z).comp (a z).M
  let H (z : Q) := (B z).comp (a z).M
  let T (i : Fin 2) (z : Q) := (Top.form z).comp ((a z).D i)
  have hs (z) (hz : z ∈ K) := (r.smooth z (r.inside hz)).smooth
  have hf (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ Top.form z :=
    (metric_smooth (hu z hz)).comp z contDiffAt_id.fst
  have hb (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ B z := (hf z hz).clm_comp (hs z hz).M
  have hh (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ H z := (hb z hz).clm_comp (hs z hz).M
  have ht (i) (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ (T i) z :=
    (hf z hz).clm_comp ((hs z hz).D i)
  have hd : ∀ᶠ L : ℝ in atTop, ∀ i, rangeBound K D L (T i) :=
    eventually_all.mpr (fun i => finite r.compact D (ht i))
  suffices ∀ᶠ L : ℝ in atTop, UniformFirst e K D S L from this.exists
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop S,
    finite r.compact D hf,finite r.compact D hb,finite r.compact D hh,hd,
    finite r.compact D (fun z hz => (hs z hz).J),
    finite r.compact D (fun z hz => (hs z hz).σ)] with L hl hl' A₁ B₁ H₁ T₁ J₁ σ₁
  refine ⟨hl,?_⟩
  intro v x cut ν h hk hg hy
  have hj (j) := partial_bound h (hs _ hk).J hg (J₁ _ hk).2 j
  have hσ := partial_bound h (hs _ hk).σ hg (σ₁ _ hk).2 .a
  have hA (j) := partial_bound h (hf _ hk) hg (A₁ _ hk).2 j
  have hB (j) := partial_bound h (hb _ hk) hg (B₁ _ hk).2 j
  refine ⟨hl,?_,?_,?_,?_,(A₁ _ hk).1,(B₁ _ hk).1,hA .t,hA .a,hB .t,hB .a,
    partial_bound h (hh _ hk) hg (H₁ _ hk).2 .a,fun i => (T₁ i _ hk).1,
    fun i => partial_bound h (ht i _ hk) hg (T₁ i _ hk).2 (.y i),?_⟩
  · rw [← Real.norm_eq_abs]; exact hj .t
  · rw [← Real.norm_eq_abs]; exact hj .a
  · rw [← Real.norm_eq_abs]; exact (σ₁ _ hk).1
  · rw [← Real.norm_eq_abs]; exact hσ
  · exact fun i => (hy i).trans (mul_le_mul_of_nonneg_right hl' (Real.sqrt_nonneg _))

theorem first (r : NormalRows.Region (symbols e) K W) (hu : ∀ z ∈ K, z.1 ∈ Ω) (D S : ℝ) :
    ∃ L, First e K D S L := by
  obtain ⟨L,hL⟩ := uniform_first r hu D S
  refine ⟨L,hL.large,?_⟩
  intro q x cut ν he h hk hg hy
  subst e
  exact hL.bound (v := state q) (cut := cut) (ν := ν) (h.packed.differentiableAt (by simp)) hk hg hy

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end

import MHDFourCusp.LowerMatrixUniform
import MHDFourCusp.LowerMatrixTransverse

/-!
# Uniform compression constants after the change of pressure unit

The only quotient by √J in the pointwise compression hypotheses
has already been bounded by a second transverse derivative. The
remaining derivatives are first variations on the compact range,
with the speed shift evaluated in normalized residual variables.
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


open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open Top (Tube)

variable {K W : Set Q} {e : Eigen} {b : Box} {ε D S B c δ : ℝ}

structure Drift (e : Eigen) (K : Set Q) (D B S : ℝ) : Prop where
  large : 1 ≤ S
  bound : ∀ {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν c ε : ℝ},
    q.e = e.scaled ε → Smooth q x → state q x ∈ K → normalized ε (state q x) ∈ K →
    (∀ j, ‖gradient (state q) x j‖ ≤ D) →
    (∀ j, ‖gradient (normalized ε ∘ state q) x j‖ ≤ D) →
    (∀ i, |partialD (.y i) q.J x| ≤ Real.sqrt (2*B) * Real.sqrt (q.J x)) →
    (q.frame x).ΛU (q.frame x).R ≤ -c → (graph q cut ν).Compression c S x

theorem drift (r : NormalRows.Region (symbols e) K W) (hu : ∀ z ∈ K, z.1 ∈ Ω) (D B : ℝ) :
    ∃ S, Drift e K D B S := by
  let d (i : Fin 2) (z : Q) := ((symbols e).coeff z).d i
  let v (z : Q) := ((symbols e).model z).L ((symbols e).coeff z).V
  have hs (z) (hz : z ∈ K) := (r.smooth z (r.inside hz)).smooth
  have hd (i) (z) (hz : z ∈ K) : ContDiffAt ℝ ∞ (d i) z := (hs z hz).d i
  have hv : ContinuousOn v K := fun z hz =>
    ((hs z hz).L.clm_apply (hs z hz).V).continuousAt.continuousWithinAt
  obtain ⟨P,hP⟩ := StripNorm.FirstRange.array r.compact D d hd
  obtain ⟨A,hA⟩ := r.compact.exists_bound_of_continuousOn hv
  obtain ⟨U,hU⟩ := uniform_first r hu D (Real.sqrt (2*B))
  let S := max 1 (max (Real.sqrt (2*B)) (max P (max (A+U) (A+2*P))))
  have hh : Real.sqrt (2*B) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hh' : max P (max (A+U) (A+2*P)) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hp,hs₁,hs₂⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp hh'
  refine ⟨S,le_max_left _ _,?_⟩
  intro q x cut ν c ε he h hk hn hg hn' hy hsign
  let w := graph q cut ν
  have h₀ : CoefficientBounds w.fields x U := hU.scale he h hn hn' hy
  have h₁ : (q.frame x).ΛU (q.frame x).V ≤ A := by
    have h₂ : (q.frame x).ΛU (q.frame x).V = v (state q x) := by
      change ((symbols q.e).model (state q x)).L ((state q x).2.2.1) = _
      rw [he]
      rfl
    rw [h₂]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hA _ hk))
  have h₂ (i) : w.d i = d i ∘ state q := by
    change (fun y => ((symbols q.e).coeff (state q y)).d i) = _
    rw [he]
    rfl
  have h₃ (i) : -P ≤ partialD (.y i) (w.d i) x := by
    rw [h₂]
    have h₄ := h.partial_bound (hd i _ hk) hg (hP i _ hk).2 (.y i)
    rw [Real.norm_eq_abs] at h₄
    exact (abs_le.mp h₄).1
  refine ⟨hsign,?_,fun i => (hy i).trans (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)),?_,?_⟩
  · intro i
    change |w.d i x| ≤ S
    rw [h₂,Function.comp_apply,← Real.norm_eq_abs]
    exact (hP i _ hk).1.trans hp
  · change (q.frame x).ΛU (q.frame x).V - partialD .a w.fields.σ x ≤ S
    linarith only [h₁,(abs_le.mp h₀.drift_a).1,hs₁]
  · change (q.frame x).ΛU (q.frame x).V - ∑ i, partialD (.y i) (w.d i) x ≤ S
    rw [Fin.sum_univ_two]
    linarith only [h₁,h₃ 0,h₃ 1,hs₂]

structure Geometry (b : Box) (q : Chart) (B c : ℝ) : Prop where
  upper : b.On (fun x => ∀ j, PressureEnergy.axis (q.U x) j ≤ 2)
  tilt : b.On (fun x => ∀ i, |q.K i x| ≤ 1)
  sign : b.On (fun x => (q.frame x).ΛU (q.frame x).R ≤ -c)
  curvature : b.On (fun x => ∀ i, transverseCurvature q i x ≤ B)

variable {u : State} {r R c₀ : ℝ}

theorem Drift.bounds (d : Drift e K D B S)
    (h : Tube b q cut u r R D c₀) (he : q.e = e.scaled ε)
    (hz : Normalized b q K D ε) (hg : Geometry b q B c)
    (hB : 0 < B) (hc : 0 ≤ c) {v : ℝ → ℝ}
    (hv : Profile v δ) (hn : 0 ≤ ν) (hs : ν*δ ≤ 1/48) :
    Bounds b q v ν δ c S := by
  have hy := transverse_slope h.toStrip hB hg.curvature
  refine ⟨hn,hs,hc,hg.upper,hg.tilt,fun _ _ _ _ => hv.bound _,
    fun _ _ _ _ => hv.lower _,?_⟩
  intro t ht z h₁
  obtain ⟨hk,hk',h₂⟩ := hz t ht z h₁
  exact d.bound he (h.smooth t ht z h₁) hk hk' (h.derivative t ht z h₁) h₂
    (hy t ht z h₁) (hg.sign t ht z h₁)

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end

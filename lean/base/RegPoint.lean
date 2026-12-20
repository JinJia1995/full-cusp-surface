import RegSource
import RegCoeff
import RegTest

/-!
# Energy density of the spatial derivatives of the difference

The same sum with B gives the energy and with each F gives the
corresponding component of its flux.
-/
namespace Cusp.Reg
open Entry Chain Filter Set LocalEnergy MeasureTheory Strip
open scoped ContDiff Topology
noncomputable section

variable {D J : Type*} {κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
  {e : κ → D} {t : κ} {σ : J → κ} {C : J → E → E →L[ℝ] E}
  {B : E → Form E} {F : J → E → Form E} {K N : ℕ}

variable [DecidableEq κ] [Fintype κ] {x : D} {u v : D → E}

def pair (e : κ → D) (B : E → Form E) (u v : D → E) (α : List κ) (x : D) :=
  B (u x) (mixed e α (u-v) x) (mixed e α (u-v) x)

def total (e : κ → D) (t : κ) (N : ℕ) (B : E → Form E) (u v : D → E) (x : D) : ℝ :=
  ∑ α ∈ Cell.spatialWords t (N+1), pair e B u v α x

omit [Fintype κ] [DecidableEq κ] in
theorem pair_smooth (e : κ → D) (α : List κ)
    (hB : ContDiffAt ℝ 1 B (u x)) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiffAt ℝ 1 (pair e B u v α) x := by
  have h := (Composition.smooth e α (hu.sub hv)).contDiffAt (x := x) |>.of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have h₀ := hB.comp x (hu.contDiffAt.of_le (by simp))
  exact (h₀.clm_apply h).clm_apply h

theorem total_smooth (e : κ → D) (t : κ) (N : ℕ)
    (hB : ContDiffAt ℝ 1 B (u x)) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiffAt ℝ 1 (total e t N B u v) x :=
  ContDiffAt.sum fun α _ => pair_smooth e α hB hu hv

theorem total_dir (e : κ → D) (t : κ) (N : ℕ) (j : κ)
    (hB : ContDiffAt ℝ 1 B (u x)) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    directional e j (total e t N B u v) x =
    ∑ α ∈ Cell.spatialWords t (N+1), directional e j (pair e B u v α) x := by
  have h := HasFDerivAt.sum (u := Cell.spatialWords t (N+1)) (fun α _ =>
    ((pair_smooth e α hB hu hv).differentiableAt le_rfl).hasFDerivAt)
  unfold directional total
  rw [h.fderiv,ContinuousLinearMap.sum_apply]

namespace System
variable {s : System e t σ C B F K N}

theorem At.compare (p : s.At u v x) :
    s.lower * spatialDensity e t N u v x ≤ total e t N B u v x ∧
    total e t N B u v x ≤ s.upper * spatialDensity e t N u v x := by
  unfold total pair spatialDensity
  rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [mixed_sub e _ p.hu p.hv, Pi.sub_apply]
  exact ⟨Finset.sum_le_sum fun _ _ => (s.metric _ p.here _).1,
    Finset.sum_le_sum fun _ _ => (s.metric _ p.here _).2⟩

variable (s : System e t σ C B F K N)
set_option maxHeartbeats 2500000 in
theorem local_bound :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {u v : D → E} {x : D}, s.At u v x →
    directional e t (total e t N B u v) x +
      (∑ j, directional e (σ j) (total e t N (F j) u v) x) ≤ H * total e t N B u v x := by
  obtain ⟨M,hm,coef⟩ := coeff_uniform e t σ s.L s.compact s.hB s.hF
    (fun j z hz => (s.hC j z hz).of_le (by simp))
  obtain ⟨R,hR,src⟩ := s.source_bound
  let T := 2*M*R + M + (Fintype.card J : ℝ)*M
  let W := Cell.spatialWords t (N+1)
  have hT : 0 ≤ T := by unfold T; positivity
  let H := (W.card : ℝ) * T / s.lower
  have hH : 0 ≤ H := div_nonneg (by positivity) s.pos.le
  refine ⟨H,hH,?_⟩
  intro u v x p
  let a : s.Sample := ⟨u,v,x,p⟩
  have du := ((contDiff_infty_iff_fderiv.mp p.hu).1 x)
  obtain ⟨size,db,df⟩ := coef u x du p.here
    (fun j => p.low [σ j] (by simp) (by simp [Ne.symm (s.spatial j)])) p.left.self_of_nhds
  have one (α) (ha : α ∈ W) :
      directional e t (pair e B u v α) x +
        (∑ j, directional e (σ j) (pair e (F j) u v α) x) ≤ T * (s.radius a)^2 := by
    have hq := Composition.smooth e α (p.hu.sub p.hv)
    have small : ‖mixed e α (u-v) x‖ ≤ s.radius a := by
      rw [mixed_sub e α p.hu p.hv,Pi.sub_apply]
      exact s.word_bound a ha
    exact column_test (B := B ∘ u) (F := fun j => F j ∘ u) (e := e) (t := t)
      (σ := σ) (C := fun j => C j (u x)) (q := mixed e α (u-v)) (x := x)
      hm hR (Real.sqrt_nonneg _) (((s.hB _ p.here).differentiableAt le_rfl).comp x du)
      (fun j => ((s.hF j _ p.here).differentiableAt le_rfl).comp x du)
      ((contDiff_infty_iff_fderiv.mp hq).1 x) (s.sym _ p.here)
      (fun j => s.symF j _ p.here) (fun j => s.fact j _ p.here) size db df small (src a α ha)
  rw [total_dir e t N t (s.hB _ p.here) p.hu p.hv]
  simp_rw [fun j => total_dir e t N (σ j) (s.hF j _ p.here) p.hu p.hv]
  rw [Finset.sum_comm (s := Finset.univ) (t := W), ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum one).trans ?_
  have he : s.radius a ^ 2 = spatialDensity e t N u v x :=
    Real.sq_sqrt (spatialDensity_nonneg _ _ _ _ _ _)
  rw [Finset.sum_const,nsmul_eq_mul,he,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p.compare.1 hH)
  rw [← mul_assoc,show H * s.lower = (W.card : ℝ) * T from div_mul_cancel₀ _ s.pos.ne']

end System

end
end Cusp.Reg

import MHDFourCusp.TiltedChartWell
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Propagating angular entrance jets over the short physical lifetime

Time here is elapsed physical time and the two angles are fixed. Only
entrance words have to be small. An ordinary bound on the second time
derivative of a mixed word suffices because its Taylor remainder has
size O(ε^100). The first angular word is recovered by integrating the
mixed time-angle word, so it needs no separate growth estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.History
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et ea ey)
open scoped ContDiff

/-- Ordered physical derivative, with the outer letter applied last. -/
def along (d : X) (f : X → ℝ) (v : X) := fderiv ℝ f v d

def EntryPair (g : X → ℝ) (v : X) (E : ℝ) : Prop :=
  |g v| ≤ E ∧ |along et g v| ≤ E

/-- At time zero the time-angle word already gives the time derivative
of the first angular word. No separate copy of this bound is used. -/
structure AngularEntry (f : X → ℝ) (v : X) (K E : ℝ) : Prop where
  angle : ∀ j, |along (ey j) f v| ≤ E
  tt : |along et (along et f) v| ≤ K
  ta : |along et (along ea f) v| ≤ K
  ty : ∀ j, EntryPair (along et (along (ey j) f)) v E
  ay : ∀ j, EntryPair (along ea (along (ey j) f)) v E
  yy : ∀ j l, EntryPair (along (ey j) (along (ey l) f)) v E

/-- The propagated estimates use only ordinary (not small) bounds
on three- and four-letter words. -/
structure AngularGrowth (f : X → ℝ) (v : X) (C : ℝ) : Prop where
  tt : |along et (along et (along et f)) v| ≤ C
  ta : |along et (along et (along ea f)) v| ≤ C
  ty : ∀ j, |along et (along et (along et (along (ey j) f))) v| ≤ C
  ay : ∀ j, |along et (along et (along ea (along (ey j) f))) v| ≤ C
  yy : ∀ j l, |along et (along et (along (ey j) (along (ey l) f))) v| ≤ C

variable {f : X → ℝ} {v : X} {θ : Angles} {a t K E C δ : ℝ}

theorem along_congr {g : X → ℝ} (eq : f =ᶠ[𝓝 v] g) (d : X) :
    along d f =ᶠ[𝓝 v] along d g := by
  filter_upwards [eq.fderiv (𝕜 := ℝ)] with w hw using DFunLike.congr_fun hw d

theorem EntryPair.congr {g : X → ℝ} (h : EntryPair f v E) (eq : f =ᶠ[𝓝 v] g) :
    EntryPair g v E := by
  rw [EntryPair, ← eq.eq_of_nhds, ← (along_congr eq et).eq_of_nhds]
  exact h

/-- Entrance data are independent of the chosen representative of the germ. -/
theorem AngularEntry.congr {g : X → ℝ} (h : AngularEntry f v K E) (eq : f =ᶠ[𝓝 v] g) :
    AngularEntry g v K E := by
  have he (d e : X) := along_congr (along_congr eq e) d
  refine ⟨?_,?_,?_,fun j => (h.ty j).congr (he et (ey j)),
    fun j => (h.ay j).congr (he ea (ey j)),
    fun j l => (h.yy j l).congr (he (ey j) (ey l))⟩
  · intro j
    rw [← (along_congr eq (ey j)).eq_of_nhds]
    exact h.angle j
  · rw [← (he et et).eq_of_nhds]
    exact h.tt
  · rw [← (he et ea).eq_of_nhds]
    exact h.ta

theorem along_smooth (hf : ContDiffAt ℝ ∞ f v) (d : X) :
    ContDiffAt ℝ ∞ (along d f) v :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem along_twice (hf : ContDiffAt ℝ ∞ f v) (d e : X) :
    along d (along e f) v = FullSchur.hess f v d e := by
  have s := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h : HasFDerivAt (along e f)
      ((ContinuousLinearMap.apply ℝ ℝ e).comp (FullSchur.hess f v)) v :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp v s.hasFDerivAt
  exact congrArg (fun L : X →L[ℝ] ℝ => L d) h.fderiv

/-- Each differentiation in a unit direction costs no extra factor
in the iterated operator norm. -/
theorem along_iterated {d : X} (hf : ContDiffAt ℝ ∞ f v) (hd : ‖d‖ ≤ 1) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (along d f) v‖ ≤ ‖iteratedFDeriv ℝ (n+1) f v‖ := by
  have h := norm_iteratedFDeriv_clm_apply_const (c := d) (n := n)
    (hf.fderiv_right (m := ∞) (by simp))
    (WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞))))
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hd)

private theorem triple {d e w : X} (hf : ContDiffAt ℝ ∞ f v)
    (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |along d (along e (along w f)) v| ≤ ‖iteratedFDeriv ℝ 3 f v‖ := by
  have hw' := along_smooth hf w
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
    (along_iterated (along_smooth hw' e) hd 0).trans
      ((along_iterated hw' he 1).trans (along_iterated hf hw 2))

/-- The ordinary upper budget may be shared by every mixed word. -/
theorem AngularGrowth.of_iterated (smooth : ContDiffAt ℝ ∞ f v)
    (bound : ∀ n : ℕ, n ≤ 4 → ‖iteratedFDeriv ℝ n f v‖ ≤ C) :
    AngularGrowth f v C := by
  have ht : ‖et‖ ≤ 1 := by simp [FullSine.et,Prod.norm_def]
  have ha : ‖ea‖ ≤ 1 := by simp [FullSine.ea,Prod.norm_def]
  have hy (j : Fin 2) : ‖ey j‖ ≤ 1 := by
    simp [FullSine.ey,Prod.norm_def,Pi.norm_single]
  have mixed {d : X} (hd : ‖d‖ ≤ 1) (j : Fin 2) :
      |along et (along et (along d (along (ey j) f))) v| ≤ C :=
    (triple (along_smooth smooth (ey j)) ht ht hd).trans
      ((along_iterated smooth (hy j) 3).trans (bound 4 le_rfl))
  exact ⟨(triple smooth ht ht ht).trans (bound 3 (by decide)),
    (triple smooth ht ht ha).trans (bound 3 (by decide)),
    mixed ht,mixed ha,fun j => mixed (hy j)⟩

private theorem ray_deriv (hg : ContDiffAt ℝ ∞ f (t,θ,a)) :
    HasDerivAt (fun s => f (s,θ,a)) (along et f (t,θ,a)) t := by
  have line : HasDerivAt (fun s : ℝ => (s,θ,a)) et t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (θ,a))
  exact (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t line

private theorem first_bound (ht : 0 ≤ t)
    (smooth : ∀ s ∈ Icc 0 t, ContDiffAt ℝ ∞ f (s,θ,a))
    (bound : ∀ s ∈ Icc 0 t, |along et f (s,θ,a)| ≤ C) :
    |f (t,θ,a)| ≤ |f (0,θ,a)| + t*C := by
  rcases ht.eq_or_lt with h|h
  · simp [← h]
  obtain ⟨s,hs,eq⟩ := FromGraph.branch_secant (fun s hs => ray_deriv (smooth s hs))
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) h
  have delta : |f (t,θ,a) - f (0,θ,a)| ≤ t*C := by
    rw [eq,sub_zero,abs_mul,abs_of_nonneg ht,mul_comm]
    exact mul_le_mul_of_nonneg_left (bound s hs) ht
  rw [← sub_add_cancel (f (t,θ,a)) (f (0,θ,a)),add_comm]
  exact (abs_add_le (f (0,θ,a)) (f (t,θ,a) - f (0,θ,a))).trans (add_le_add le_rfl delta)

private theorem second_bound (ht : 0 ≤ t)
    (smooth : ∀ s ∈ Icc 0 t, ContDiffAt ℝ ∞ f (s,θ,a))
    (entry : EntryPair f (0,θ,a) E)
    (bound : ∀ s ∈ Icc 0 t, |along et (along et f) (s,θ,a)| ≤ C) :
    |f (t,θ,a)| ≤ E + t*E + C/2*t^2 := by
  rcases ht.eq_or_lt with h|h
  · simpa only [← h,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using entry.1
  have rem := SquareRoot.taylor_bound (f := fun s => f (s,θ,a))
    (g := fun s => along et f (s,θ,a)) (k := fun s => along et (along et f) (s,θ,a)) h
    (fun s hs => ray_deriv (smooth _ hs))
    (fun s hs => ray_deriv (along_smooth (smooth _ hs) et))
    (fun s hs => bound _ (Ioo_subset_Icc_self hs))
  obtain ⟨e₁,e₂⟩ := abs_le.mp entry.1
  obtain ⟨d₁,d₂⟩ := abs_le.mp entry.2
  obtain ⟨r₁,r₂⟩ := abs_le.mp rem
  exact abs_le.mpr ⟨by linarith only [r₁,e₁,mul_le_mul_of_nonneg_left d₁ ht],
    by linarith only [r₂,e₂,mul_le_mul_of_nonneg_left d₂ ht]⟩

/-- A fixed-interval version. The factor of two reserved in the
angular budget also pays for integrating the first angular word. -/
theorem AngularEntry.blocks (entry : AngularEntry f (0,θ,a) (K/2) E)
    (ht : t ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (time : t*C ≤ K/2) (price : E + t*E + C/2*t^2 ≤ δ/2)
    (smooth : ∀ s ∈ Icc 0 t, ContDiffAt ℝ ∞ f (s,θ,a))
    (growth : ∀ s ∈ Icc 0 t, AngularGrowth f (s,θ,a) C) :
    AngularBlocks f (t,θ,a) K δ := by
  have fee : E ≤ δ/2 :=
    ((le_add_of_nonneg_right (mul_nonneg ht.1 hE)).trans
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg hC (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg t)))).trans price
  have nn := hE.trans fee
  have top := right_mem_Icc.mpr ht.1
  have s₂ (d e : X) (s : ℝ) (hs : s ∈ Icc 0 t) :=
    along_smooth (along_smooth (smooth s hs) e) d
  have first (d : X) (start : |along et (along d f) (0,θ,a)| ≤ K/2)
      (gain : ∀ u ∈ Icc 0 t, |along et (along et (along d f)) (u,θ,a)| ≤ C) :
      |FullSchur.hess f (t,θ,a) et d| ≤ K := by
    rw [← along_twice (smooth t top)]
    exact ((first_bound ht.1 (s₂ et d) gain).trans (add_le_add start time)).trans_eq (add_halves K)
  have mixed (d e : X) (start : EntryPair (along d (along e f)) (0,θ,a) E)
      (gain : ∀ u ∈ Icc 0 t, |along et (along et (along d (along e f))) (u,θ,a)| ≤ C)
      (s : ℝ) (hs : s ∈ Icc 0 t) : |along d (along e f) (s,θ,a)| ≤ δ/2 := by
    have sub : Icc (0:ℝ) s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    apply (second_bound hs.1 (fun u hu => s₂ d e u (sub hu)) start
      (fun u hu => gain u (sub hu))).trans
    exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2 hE))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2)
        (div_nonneg hC (by norm_num : (0:ℝ) ≤ 2)))).trans price
  have ty (j : Fin 2) := mixed et (ey j) (entry.ty j) (fun u hu => (growth u hu).ty j)
  have finish (d e : X) (h : |along d (along e f) (t,θ,a)| ≤ δ/2) :
      |FullSchur.hess f (t,θ,a) d e| ≤ δ := by
    rw [← along_twice (smooth t top)]
    exact h.trans (by linarith only [nn])
  refine ⟨?_,first et entry.tt (fun u hu => (growth u hu).tt),
    first ea entry.ta (fun u hu => (growth u hu).ta),
    fun j => finish et (ey j) (ty j t top),
    fun j => finish ea (ey j) (mixed ea (ey j) (entry.ay j)
      (fun u hu => (growth u hu).ay j) t top),
    fun j l => finish (ey j) (ey l) (mixed (ey j) (ey l) (entry.yy j l)
      (fun u hu => (growth u hu).yy j l) t top)⟩
  intro j
  have d := first_bound ht.1 (fun u hu => along_smooth (smooth u hu) (ey j)) (ty j)
  exact (d.trans (add_le_add ((entry.angle j).trans fee)
    (mul_le_of_le_one_left nn ht.2))).trans_eq (add_halves δ)

/-- Fix the error coefficient before choosing the amplitude. The
threshold is independent of the field, label, angles, and clock. -/
theorem angular_taylor {K D D₀ C : ℝ} (hK : 0 < K) (hD : 0 < D)
    (hD₀ : 0 ≤ D₀) (hC : 0 ≤ C) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {f : X → ℝ} {θ : Angles} {a t : ℝ},
      t ∈ Icc 0 (4*ε^50) →
      (∀ u ∈ Icc 0 t, ContDiffAt ℝ ∞ f (u,θ,a)) →
      AngularEntry f (0,θ,a) (K/2) (D₀*ε^53) →
      (∀ u ∈ Icc 0 t, AngularGrowth f (u,θ,a) C) →
      AngularBlocks f (t,θ,a) K (D*ε^52) := by
  have short : ∀ᶠ x : ℝ in 𝓝 0, 4*x^50 < 1 :=
    (show ContinuousAt (fun x : ℝ => 4*x^50) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have cap : ∀ᶠ x : ℝ in 𝓝 0, 4*x^50*C < K/2 :=
    (show ContinuousAt (fun x : ℝ => 4*x^50*C) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos hK)
  have small : ∀ᶠ x : ℝ in 𝓝 0, D₀*x + 4*D₀*x^51 + 8*C*x^48 < D/2 :=
    (show ContinuousAt (fun x : ℝ => D₀*x + 4*D₀*x^51 + 8*C*x^48) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos hD)
  filter_upwards [self_mem_nhdsWithin,((short.and cap).and small).filter_mono nhdsWithin_le_nhds]
    with ε he h
  change 0 < ε at he
  intro f θ a t ht smooth entry growth
  have hE : 0 ≤ D₀*ε^53 := by positivity
  refine entry.blocks ⟨ht.1,ht.2.trans h.1.1.le⟩ hC hE
    ((mul_le_mul_of_nonneg_right ht.2 hC).trans h.1.2.le) ?_ smooth growth
  calc
    _ ≤ D₀*ε^53 + (4*ε^50)*(D₀*ε^53) + C/2*(4*ε^50)^2 :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2 hE))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) (by positivity))
    _ = (D₀*ε + 4*D₀*ε^51 + 8*C*ε^48)*ε^52 := by ring
    _ ≤ D/2*ε^52 := mul_le_mul_of_nonneg_right h.2.le (by positivity)
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Top.Joint.History
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.History.AngularEntry.congr
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.History.AngularGrowth.of_iterated
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.History.angular_taylor

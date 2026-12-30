import MHDFourCusp.TiltedMovingAbsolute
import MHDFourCusp.CuspScalingLimits

/-!
# Uniform limits on magnified intervals about a moving label

Neither regularity nor a modulus of convergence is imposed on
the center. The only scale is the square root of the true
terminal compression rate times the remaining physical time.
-/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Zoom
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X ea)
open Roof (below slab terminal follow inset sectionAt)
open scoped ContDiff

variable {d τ t₀ R a b l : ℝ} {A : ℝ → ℝ} {T q : Angles → ℝ} {z : Angles}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F]

def scale (d τ t : ℝ) := Real.sqrt (d*(τ-t))
def label (A : ℝ → ℝ) (d τ t s : ℝ) := A t + scale d τ t * s
def point (A : ℝ → ℝ) (d t₀ : ℝ) (T : Angles → ℝ) (z : Angles) (t s : ℝ) : X :=
  (t-t₀,z,label A d (t₀+T z) t s)

theorem positive (hd : 0 < d) {t : ℝ} (ht : t < τ) : 0 < scale d τ t :=
  Real.sqrt_pos.mpr (mul_pos hd (sub_pos.mpr ht))

theorem square (hd : 0 < d) {t : ℝ} (ht : t < τ) : (scale d τ t)^2 = d*(τ-t) :=
  Real.sq_sqrt (mul_pos hd (sub_pos.mpr ht)).le

theorem vanishes (d τ : ℝ) : Tendsto (scale d τ) (𝓝[<] τ) (𝓝 0) := by
  have hc : Continuous (scale d τ) := by unfold scale; fun_prop
  simpa [scale] using ((hc.tendsto τ).mono_left (nhdsWithin_le_nhds (s := Iio τ)))

@[simp] theorem label_center (A : ℝ → ℝ) (d τ t : ℝ) : label A d τ t 0 = A t := by simp [label]

theorem label_step (A : ℝ → ℝ) (d τ t s : ℝ) :
    HasDerivAt (label A d τ t) (scale d τ t) s := by
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (scale d τ t)).const_add (A t)

theorem shrinks (_hR : 0 < R) (lim : Tendsto A (𝓝[<] τ) (𝓝 l)) (d : ℝ)
    {I : Set ℝ} (hi : I ∈ 𝓝 l) :
    ∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc (-R) R, label A d τ t s ∈ I := by
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hi
  have price := (lim.dist (tendsto_const_nhds (x := l))).add ((vanishes d τ).abs.mul_const R)
  have late := price.eventually (gt_mem_nhds (show dist l l + |(0:ℝ)| * R < δ by simpa using hδ))
  filter_upwards [late] with t ht
  intro s hs
  apply sub
  rw [Metric.mem_ball,label]
  have move : dist (A t + scale d τ t*s) (A t) ≤ |scale d τ t| * R := by
    rw [Real.dist_eq,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg _)
  exact (dist_triangle _ (A t) _).trans_lt
    ((add_le_add move le_rfl).trans_lt (by rw [add_comm]; exact ht))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem postcompose {G : ℝ → ℝ → E} {x : E} {f : E → F}
    (lim : TendstoUniformlyOn G (fun _ => x) (𝓝[<] τ) (Icc (-R) R))
    (cont : ContinuousAt f x) :
    TendstoUniformlyOn (fun t s => f (G t s)) (fun _ => f x) (𝓝[<] τ) (Icc (-R) R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  obtain ⟨η,hη,near⟩ := Metric.continuousAt_iff.mp cont δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim η hη] with t ht
  intro s hs
  rw [dist_comm]
  exact near ((dist_comm _ _).trans_lt (ht s hs))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem profile {f : X → E} (hR : 0 < R)
    (lim : Tendsto A (𝓝[<] (t₀+T z)) (𝓝 (q z))) (d : ℝ)
    (inside : q z ∈ Ioo a b)
    (uniform : TendstoUniformlyOn (fun r x => f (inset T r x)) (terminal T f)
      (𝓝[<] 0) (slab a b))
    (cont : ContinuousAt (terminal T f) (z,q z)) :
    TendstoUniformlyOn (fun t s => f (point A d t₀ T z t s)) (fun _ => follow T q f z)
      (𝓝[<] (t₀+T z)) (Icc (-R) R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  let I := {l : ℝ | dist (follow T q f z) (terminal T f (z,l)) < δ/2}
  have near : I ∈ 𝓝 (q z) := by
    have pair : ContinuousAt (fun l : ℝ => (z,l)) (q z) := continuousAt_const.prodMk_nhds continuousAt_id
    have c := (tendsto_const_nhds (x := follow T q f z)).dist (cont.tendsto.comp pair.tendsto)
    exact c.eventually (gt_mem_nhds (show dist (follow T q f z) (terminal T f (z,q z)) < δ/2 by
      change dist (follow T q f z) (follow T q f z) < δ/2
      rw [dist_self]; positivity))
  have time : Tendsto (fun t => t-(t₀+T z)) (𝓝[<] (t₀+T z)) (𝓝[<] 0) := by
    simpa using elapsed (t₀+T z) 0
  have bound := time.eventually (Metric.tendstoUniformlyOn_iff.mp uniform (δ/2) (by positivity))
  filter_upwards [bound,shrinks hR lim d (inter_mem (isOpen_Ioo.mem_nhds inside) near)]
    with t ht room
  intro s hs
  let x := (z,label A d (t₀+T z) t s)
  have hx : x ∈ slab a b := (room s hs).1
  have eq : inset T (t-(t₀+T z)) x = point A d t₀ T z t s := by
    rw [Roof.inset_eq]
    exact Prod.ext (show T z+(t-(t₀+T z)) = t-t₀ by ring) rfl
  have fee := ht x hx
  rw [eq] at fee
  exact (dist_triangle _ (terminal T f x) _).trans_lt
    ((add_lt_add (show dist (follow T q f z) (terminal T f x) < δ/2 from (room s hs).2)
      fee).trans_eq (add_halves δ))

#print axioms shrinks
#print axioms profile
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Zoom
end

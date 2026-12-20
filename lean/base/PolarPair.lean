import LowMatch

/-!
# Cancellation along the polarization in the low order flux

The derivative of A₀M annihilates the pair (R,R). The polarization
on the physical graph provides the differentiable curve needed here.
The index of the multiplier family need not itself be differentiable.
We retain both mixed terms after splitting a state into its component
orthogonal to the kernel and its component in the kernel.
-/

namespace Cusp.LowTest
open LocalEnergy Coercive
open scoped Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem shift_label {s : ℝ} {u : ℝ → V} {v : V} (h : HasDerivAt u v s) :
    HasDerivAt (fun r => u (r+s)) v 0 := by
  have hd := h.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).add_const s) (zero_add s).symm
  rw [one_smul] at hd
  exact hd

/-- Differentiate the zero quadratic form. The two terms involving
the derivative of R vanish at the center by symmetry and the kernel
identity there. -/
theorem kernel_pair {A : ℝ → Form V} {A' : Form V} {R : ℝ → V} {R' : V}
    (ha : HasDerivAt A A' 0) (hr : HasDerivAt R R' 0)
    (hs : ∀ v w, A 0 v w = A 0 w v) (hk : ∀ᶠ s in 𝓝 (0 : ℝ), A s (R s) = 0) :
    A' (R 0) (R 0) = 0 := by
  have he : (fun s => A s (R s) (R s)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [hk] with s h
    rw [h]
    rfl
  have hd := (quadratic_rule ha hr hs).congr_of_eventuallyEq he.symm
  have hz := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa only [hk.self_of_nhds, ContinuousLinearMap.zero_apply, mul_zero, zero_add] using hz

variable {K : Type*} [TopologicalSpace K] {f : Family K V}

/-- It suffices to have a differentiable null vector on the label
line whose value at the center is the selected polarization. -/
theorem Jet.Ba_cancel (j : Jet f) {R : ℝ → V} {R' : V}
    (hr : HasDerivAt R R' 0) (h0 : R 0 = f.R j.k)
    (hk : ∀ᶠ s in 𝓝 (0 : ℝ), f.M (j.κ j.t (s+j.a)) (R s) = 0) :
    j.Ba (f.R j.k) (f.R j.k) = 0 := by
  rw [← h0]
  apply kernel_pair (A := fun s => B f (j.κ j.t (s+j.a)))
    (shift_label (V := Form V) j.dBa) hr
  · intro v w
    simp only [B, ContinuousLinearMap.comp_apply]
    rw [f.adjoint _ v w, f.symm _ v (f.M _ w)]
  · filter_upwards [hk] with s hs
    rw [B, ContinuousLinearMap.comp_apply, hs, map_zero]

/-- An operator norm bound converted to the metric of the multiplier. -/
theorem metric_pair (k : K) {A : Form V} {C H : ℝ} (hA : ‖A‖ ≤ C) (hh : 1 ≤ H)
    (hs : ∀ v, ‖v‖ ^ 2 ≤ H * f.sq k v) (u v : V) :
    |A u v| ≤ C * H * (Real.sqrt (f.sq k u) * Real.sqrt (f.sq k v)) := by
  have hc := (norm_nonneg A).trans hA
  have hH := zero_le_one.trans hh
  have hb (w : V) : ‖w‖ ≤ Real.sqrt H * Real.sqrt (f.sq k w) := by
    have hw := Real.sqrt_le_sqrt (hs w)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hH] at hw
  rw [← Real.norm_eq_abs]
  refine (A.le_opNorm₂ u v).trans ?_
  calc
    _ ≤ C * (Real.sqrt H * Real.sqrt (f.sq k u)) *
        (Real.sqrt H * Real.sqrt (f.sq k v)) :=
      mul_le_mul (mul_le_mul hA (hb u) (norm_nonneg _) hc) (hb v) (norm_nonneg _)
        (by positivity)
    _ = C * (Real.sqrt H) ^ 2 * (Real.sqrt (f.sq k u) * Real.sqrt (f.sq k v)) := by ring
    _ = _ := by rw [Real.sq_sqrt hH]

/-- The kernel component contributes only through its pairing with
the orthogonal component. No bound on its square is needed. -/
theorem Point.Ba_pair (p : Point f) {C H : ℝ}
    (h0 : p.j.Ba (f.R p.j.k) (f.R p.j.k) = 0)
    (hB : ‖p.j.Ba‖ ≤ C) (hh : 1 ≤ H) (hs : ∀ v, ‖v‖ ^ 2 ≤ H * f.sq p.j.k v) (z : V) :
    |p.j.Ba z z| ≤ 2 * C * H * (f.sq p.j.k (f.perp p.j.k z) +
      Real.sqrt (f.sq p.j.k (f.perp p.j.k z)) *
        Real.sqrt (f.sq p.j.k (z - f.perp p.j.k z))) := by
  let u := f.perp p.j.k z
  let v := z - u
  have hv : v = (f.A p.j.k (f.R p.j.k) z / f.sq p.j.k (f.R p.j.k)) • f.R p.j.k := by
    unfold v u Family.perp
    rw [sub_sub_cancel]
  have hz : p.j.Ba v v = 0 := by
    simp only [hv, map_smul, ContinuousLinearMap.smul_apply, h0, smul_zero]
  have he : p.j.Ba z z = (p.j.Ba u u + p.j.Ba u v) + p.j.Ba v u := by
    calc
      _ = p.j.Ba (u + v) (u + v) := by rw [show u + v = z from add_sub_cancel _ _]
      _ = _ := by
        simp only [map_add, ContinuousLinearMap.add_apply, hz, add_zero]
        exact add_right_comm _ _ _
  have hb := metric_pair p.j.k hB hh hs
  have hu := hb u u
  rw [Real.mul_self_sqrt (f.sq_nonneg _ _)] at hu
  have h1 := mul_nonneg (mul_nonneg ((norm_nonneg p.j.Ba).trans hB) (zero_le_one.trans hh))
    (f.sq_nonneg p.j.k u)
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hu (hb u v))) (hb v u)).trans ?_)
  change _ ≤ 2 * C * H * (f.sq p.j.k u +
    Real.sqrt (f.sq p.j.k u) * Real.sqrt (f.sq p.j.k v))
  linarith only [h1]

end
end Cusp.LowTest

namespace Cusp.StripNorm.LowLink
open Frame
open scoped Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}
  {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {ν : ℝ} {p : LowTest.Point f}
  (g : LowLink e t a y b q r S η x ν p) (h : AtPoint e t a y b q r φ l U A U₀ S x)
include g h

/-- LowLink identifies the normal operator near the center and the
polarization at the center. Use the physical polarization on the line
to differentiate, even if the parameter of the family is irregular. -/
theorem Ba_cancel : p.j.Ba (f.R p.j.k) (f.R p.j.k) = 0 := by
  have hd := along_graph (F := E) (x := x) (A := fun w => (b.coeff w).R)
    e a h.graph (h.regular.smooth.R.differentiableAt (by simp))
  refine p.j.Ba_cancel hd ?_ ?_
  · rw [FromGraph.line_zero]
    exact g.polarization.symm
  · have ht : Filter.Tendsto (FromGraph.line x (e a)) (𝓝 0) (𝓝 x) := by
      simpa only [FromGraph.line_zero] using (FromGraph.line_deriv x (e a)).continuousAt.tendsto
    filter_upwards [g.label, ht.eventually h.chart.kernel] with s hs hk
    rw [hs.2.2.2.1]
    exact hk

theorem Ba_pair {C H : ℝ} (hB : ‖p.j.Ba‖ ≤ C) (hh : 1 ≤ H)
    (hs : ∀ v, ‖v‖ ^ 2 ≤ H * f.sq p.j.k v) (z : E) :
    |p.j.Ba z z| ≤ 2 * C * H * (f.sq p.j.k (f.perp p.j.k z) +
      Real.sqrt (f.sq p.j.k (f.perp p.j.k z)) *
        Real.sqrt (f.sq p.j.k (z - f.perp p.j.k z))) :=
  p.Ba_pair (g.Ba_cancel h) hB hh hs z

end
end Cusp.StripNorm.LowLink

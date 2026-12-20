import LowTest

/-!
# Summing the projected column estimates

We split each weight equally between the two factors of the mixed term.
Cauchy–Schwarz then gives the product of the two column lengths with
constant one, independently of the number of commutations.
-/

namespace Cusp.LowTest.Columns

open Coercive Orders

variable {K V ι : Type*} [TopologicalSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Family K V}

theorem weighted_cross (T : Finset ι) (β : ι → ℝ) (r : ℝ) (hr : 0 ≤ r)
    {u w : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) :
    weighted T β r (fun i => Real.sqrt (u i) * Real.sqrt (w i)) ≤
      Real.sqrt (weighted T β r u) * Real.sqrt (weighted T β r w) := by
  let a := fun i => r ^ (2 * β i)
  have ha (i : ι) : 0 ≤ a i := Real.rpow_nonneg hr _
  let b := fun (z : ι → ℝ) i => Real.sqrt (a i) * Real.sqrt (z i)
  have sq (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
      (∑ i ∈ T, b z i ^ 2) = weighted T β r z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold b
    rw [mul_pow, Real.sq_sqrt (ha i), Real.sq_sqrt (hz i)]
  have prod : weighted T β r (fun i => Real.sqrt (u i) * Real.sqrt (w i)) =
      ∑ i ∈ T, b u i * b w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold b
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (ha i)]
  rw [prod, ← sq u hu, ← sq w hw]
  exact (Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq T (b u) (b w))).trans_eq
    (Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)

variable (v : Columns f ι) (T : Finset ι) (β : ι → ℝ) (r : ℝ)

theorem cross (hr : 0 ≤ r) :
    weighted T β r (fun i =>
      Real.sqrt (v.p.x2 (v.Z i)) * Real.sqrt (v.p.y2 (v.Z i) (v.Y i))) ≤
      v.x T β r * v.y T β r :=
  weighted_cross T β r hr (fun i => v.p.x2_nonneg (v.Z i))
    (fun i => v.p.y2_nonneg (v.Z i) (v.Y i))

/-- The terms with coefficients D and W and the signed remainder sum
exactly. Only the mixed term requires a sign assumption on its coefficient. -/
theorem errors_le {ν A D W : ℝ} (remainder : ι → ℝ) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (h : ∀ i ∈ T, v.p.residual ν (v.Z i) (v.Y i) + v.other i ≤
      D * (v.p.x2 (v.Z i) + v.p.y2 (v.Z i) (v.Y i)) +
      A * (v.p.x2 (v.Z i) +
        Real.sqrt (v.p.x2 (v.Z i)) * Real.sqrt (v.p.y2 (v.Z i) (v.Y i))) +
      W * (v.p.j.J v.p.j.t v.p.j.a * (f.sq v.p.j.k (v.Z i) + (v.Y i)^2)) +
      remainder i) :
    v.errors T β r ν ≤
      D * ((v.x T β r)^2 + (v.y T β r)^2) +
      A * ((v.x T β r)^2 + v.x T β r * v.y T β r) +
      W * weighted T β r (fun i =>
        v.p.j.J v.p.j.t v.p.j.a * (f.sq v.p.j.k (v.Z i) + (v.Y i)^2)) +
      weighted T β r remainder := by
  rw [v.xsq T β r hr, v.ysq T β r hr]
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (v.cross T β r hr)) hA)) le_rfl) le_rfl)
  unfold errors weighted
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  exact (mul_le_mul_of_nonneg_left (h i hi) (Real.rpow_nonneg hr (2 * β i))).trans_eq (by ring)

end Cusp.LowTest.Columns

import PlaneMinimum

/-!
# The quadratic minimum on a terminal fiber

At the time of first contact only the spacing itself is known to
converge. We test the Taylor inequality on the two sides of the point
of contact. Nonnegativity of the limit at these two points forces
the first derivative at the contact label to tend to zero.
-/
namespace Cusp.SimpleWave
open Filter Set
open scoped Topology

/-- Taylor bounds along the segment from a to x, in either direction. -/
theorem fiber_taylor {f g k : ℝ → ℝ} {r a x c C : ℝ}
    (ha : a ∈ Icc (-r) r) (hx : x ∈ Icc (-r) r)
    (h : ∀ y ∈ Icc (-r) r, HasDerivAt f (g y) y ∧ HasDerivAt g (k y) y ∧
      c ≤ k y ∧ k y ≤ C) :
    f a + g a * (x-a) + c/2*(x-a)^2 ≤ f x ∧
    f x ≤ f a + g a * (x-a) + C/2*(x-a)^2 := by
  let p := fun t : ℝ => a + t*(x-a)
  have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : p t ∈ Icc (-r) r := by
    have eq : p t = (1-t) • a + t • x := by
      unfold p
      rw [smul_eq_mul,smul_eq_mul]
      ring
    rw [eq]
    exact (convex_Icc (𝕜 := ℝ) (-r) r) ha hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have dp (t : ℝ) : HasDerivAt p (x-a) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (x-a)).const_add a
  let u := fun t => f (p t)
  let v := fun t => g (p t) * (x-a)
  let w := fun t => k (p t) * (x-a) * (x-a)
  have du (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt u (v t) t :=
    (h _ (inside t ht)).1.comp t (dp t)
  have dv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt v (w t) t :=
    ((h _ (inside t ht)).2.1.comp t (dp t)).mul_const (x-a)
  have bounds (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      c*(x-a)^2 ≤ w t ∧ w t ≤ C*(x-a)^2 := by
    obtain ⟨low,high⟩ := (h _ (inside t (Ioo_subset_Icc_self ht))).2.2
    unfold w
    rw [mul_assoc,← sq]
    exact ⟨mul_le_mul_of_nonneg_right low (sq_nonneg _),
      mul_le_mul_of_nonneg_right high (sq_nonneg _)⟩
  have upper := SquareRoot.taylor_upper (f := u) (g := v) (k := w)
    (M := C*(x-a)^2) zero_lt_one du dv (fun t ht => (bounds t ht).2)
  have lower := SquareRoot.taylor_upper (f := fun t => -u t) (g := fun t => -v t)
    (k := fun t => -w t) (M := -(c*(x-a)^2)) zero_lt_one
    (fun t ht => (du t ht).neg) (fun t ht => (dv t ht).neg)
    (fun t ht => neg_le_neg (bounds t ht).1)
  have p₀ : p 0 = a := by simp [p]
  have p₁ : p 1 = x := by unfold p; ring
  simp only [u,v,p₀,p₁,one_mul] at upper lower
  exact ⟨by linarith only [lower],by linarith only [upper]⟩

set_option maxHeartbeats 1000000 in
theorem fiber_minimum {α : Type*} {L : Filter α} [L.NeBot]
    {F : ℝ → ℝ} {f g k : α → ℝ → ℝ} {a r c C : ℝ}
    (ha : |a| < r) (hz : F a = 0) (hn : ∀ x ∈ Icc (-r) r, 0 ≤ F x)
    (lim : ∀ x ∈ Icc (-r) r, Tendsto (fun s => f s x) L (𝓝 (F x)))
    (hc : 0 < c)
    (smooth : ∀ᶠ s in L, ∀ x ∈ Icc (-r) r,
      HasDerivAt (f s) (g s x) x ∧ HasDerivAt (g s) (k s x) x ∧ c ≤ k s x ∧ k s x ≤ C) :
    ∀ x ∈ Icc (-r) r, c/2*(x-a)^2 ≤ F x ∧ F x ≤ C/2*(x-a)^2 := by
  have mem : a ∈ Icc (-r) r := abs_le.mp ha.le
  have hC : 0 < C := by
    obtain ⟨s,hs⟩ := smooth.exists
    obtain ⟨low,high⟩ := (hs a mem).2.2
    exact hc.trans_le (low.trans high)
  have slope : Tendsto (fun s => g s a) L (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let h := min (r-|a|) (ε/C)
    have hh : 0 < h := lt_min (sub_pos.mpr ha) (div_pos hε hC)
    have hr : h ≤ r-|a| := min_le_left _ _
    have hsmall : h*C ≤ ε := (le_div_iff₀ hC).mp (min_le_right _ _)
    have left : a-h ∈ Icc (-r) r := by
      constructor <;> linarith only [hr,hh,le_abs_self a,neg_le_abs a]
    have right : a+h ∈ Icc (-r) r := by
      constructor <;> linarith only [hr,hh,le_abs_self a,neg_le_abs a]
    have test (x : ℝ) (hx : x ∈ Icc (-r) r) :
        ∀ᶠ s in L, f s a - f s x + C/2*h^2 < ε*h := by
      have small : F a - F x + C/2*h^2 < ε*h := by
        rw [hz]
        linarith only [hn x hx,mul_le_mul_of_nonneg_right hsmall hh.le,mul_pos hε hh]
      exact (((lim a mem).sub (lim x hx)).add (tendsto_const_nhds (x := C/2*h^2))).eventually
        (gt_mem_nhds small)
    filter_upwards [smooth,test _ left,test _ right] with s hs hl hr'
    have lo := (fiber_taylor mem right hs).2
    have hi := (fiber_taylor mem left hs).2
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor
    · apply lt_of_mul_lt_mul_right _ hh.le
      linarith only [lo,hr']
    · apply lt_of_mul_lt_mul_right _ hh.le
      linarith only [hi,hl]
  intro x hx
  have line := (lim a mem).add (slope.mul (tendsto_const_nhds (x := x-a)))
  have estimate := smooth.mono fun s hs => fiber_taylor mem hx hs
  have lower := le_of_tendsto_of_tendsto (line.add (tendsto_const_nhds (x := c/2*(x-a)^2)))
    (lim x hx) (estimate.mono fun _ h => h.1)
  have upper := le_of_tendsto_of_tendsto (lim x hx)
    (line.add (tendsto_const_nhds (x := C/2*(x-a)^2))) (estimate.mono fun _ h => h.2)
  simpa only [hz,zero_mul,zero_add] using And.intro lower upper

end Cusp.SimpleWave

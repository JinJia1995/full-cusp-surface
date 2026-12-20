import FriedrichsNativeCoordinates
import FriedrichsExactPatch
import FriedrichsTruncationCore

namespace Cusp.LocalConstruction
open Set Strip Filter Cusp.Cartesian
open scoped ContDiff Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

def nativeJoin (t : ℝ) (x : Point 2) : Space 2 :=
  fun j => j.elim t x

@[simp] theorem nativeJoin_time (t : ℝ) (x : Point 2) :
    time 2 (nativeJoin t x) = t := rfl

@[simp] theorem nativeJoin_longitudinal (t : ℝ) (x : Point 2) :
    longitudinal 2 (nativeJoin t x) = x 0 := rfl

/-- Finite propagation glues exact localized solutions into one solution
with the full, uncut initial trace. -/
theorem actual_finite_patch
    {R₀ : ℝ} (hR₀ : 0 < R₀) (period : Fin 2 → ℝ) (hp : ∀ j, 0 < period j)
    (hp' : p = period 0) (hq' : q = period 1)
    (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (B : E → Cusp.LocalEnergy.Form E) (Ω H : Set E)
    (sys : Cusp.Branch.Symmetric A D B Ω) (hH : IsCompact H) (hHΩ : H ⊆ Ω)
    (f u₀ : Cylinder3 p q → E) {τ : ℝ} (hτ : 0 < τ)
    (V : ℝ → ℝ × Cylinder3 p q → E)
    (hV₀ : ∀ R, 1 ≤ R → ∀ x, V R (0,x) = f x + cylinderTruncate R u₀ x)
    (hVa : ∀ R, 1 ≤ R → ∀ t ∈ Ioo (-τ) τ, ∀ x, V R (t,x) ∈ H)
    (hVs : ∀ R, 1 ≤ R → ContDiffOn ℝ ∞
      (fun z : ℝ × Point 2 => V R (z.1,cover3 z.2)) (Ioo (-τ) τ ×ˢ univ))
    (hVe : ∀ R, 1 ≤ R → ∀ t ∈ Ioo (-τ) τ, ∀ y : Point 2,
      let g := fun (z : ℝ × Point 2) => V R (z.1,cover3 z.2)
      fderiv ℝ g (t,y) (1,0) +
        ∑ j : Fin 3, (Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j (g (t,y))
          (fderiv ℝ g (t,y) (0,Pi.single j 1)) = 0) :
    ∃ (radius : ℕ → ℝ) (U : ℝ × Cylinder3 p q → E),
      (∀ n, 1 ≤ radius n) ∧
      let s := Ioo (-(τ/4)) (τ/4)
      let g := fun (z : ℝ × Point 2) => U (z.1,cover3 z.2)
      ContDiffOn ℝ ∞ g (s ×ˢ univ) ∧ (∀ x, U (0,x) = f x + u₀ x) ∧
      (∀ t ∈ s, ∀ x, U (t,x) ∈ H) ∧
      (∀ t ∈ s, ∀ y : Point 2, fderiv ℝ g (t,y) (1,0) +
        ∑ j : Fin 3, (Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j (g (t,y))
          (fderiv ℝ g (t,y) (0,Pi.single j 1)) = 0) ∧
      (∀ (n : ℕ) t, t ∈ s → ∀ x : Cylinder3 p q, |x.1| < n → U (t,x) = V (radius n) (t,x)) ∧
      (∀ t ∈ s, ∀ x : Point 2, ∀ n : ℕ, |x 0| < n → g =ᶠ[𝓝 (t,x)]
        (fun z : ℝ × Point 2 => V (radius n) (z.1,cover3 z.2))) := by
  obtain ⟨ν,hν,hcompare⟩ := native_band_comparison hR₀ period hp sys hH hHΩ
  let radius : ℕ → ℝ := fun n => n + ν*τ + 1
  have hn (n : ℕ) : 1 ≤ radius n := by dsimp [radius]; linarith [(show (0:ℝ) ≤ n by positivity),mul_nonneg hν hτ.le]
  let s := Ioo (-(τ/4)) (τ/4)
  have hs : s ⊆ Ioo (-τ) τ := Ioo_subset_Ioo (by linarith) (by linarith)
  have hs₀ : (0:ℝ) ∈ s := ⟨by linarith,by linarith⟩
  choose N hNs hNp hNv hNe using fun n : ℕ =>
    cylinder_solution_native period hp' hq' A D (V (radius n)) hτ (hVs _ (hn n)) (hVe _ (hn n))
  have hN (n : ℕ) (z : Space 2) (hz : time 2 z ∈ s) : N n z ∈ H ∧ equation A D (N n) z := by
    refine ⟨?_,hNe n z hz⟩
    rw [hNv n z (Ioo_subset_Icc_self hz)]
    exact hVa _ (hn n) _ (hs hz) _
  have hstable (n m : ℕ) (hnm : n ≤ m) (t : ℝ) (ht : t ∈ s) (x : Cylinder3 p q)
      (hx : |x.1| < n) : V (radius m) (t,x) = V (radius n) (t,x) := by
    let z := nativeJoin t (cylinderSection x)
    have hz : time 2 z ∈ s := ht
    have he (k : ℕ) : N k z = V (radius k) (t,x) := by
      rw [hNv k z (Ioo_subset_Icc_self hz)]
      change V (radius k) (t,cover3 (cylinderSection x)) = _
      rw [cover3_cylinderSection]
    rw [← he m,← he n]
    apply hcompare (N m) (N n) (-(τ/4)) (τ/4) 0 (hNs m) (hNs n) (hNp m) (hNp n)
      (hN m) (hN n) hs₀ z hz (1/2) (by norm_num)
    intro y hy hdist
    rw [sub_zero] at hdist
    have hdist' : |longitudinal 2 y-x.1| ≤ ν*|t|+1/2 := hdist
    have ht' : |t| ≤ τ := (abs_lt.mpr (hs ht)).le
    have hy' : |longitudinal 2 y| ≤ radius n := by
      calc
        _ = |(longitudinal 2 y-x.1)+x.1| := by rw [sub_add_cancel]
        _ ≤ |longitudinal 2 y-x.1| + |x.1| := abs_add_le _ _
        _ ≤ _ := by
          have H := mul_le_mul_of_nonneg_left ht' hν
          dsimp [radius]
          linarith [hx.le]
    have hy'' : |longitudinal 2 y| ≤ radius m := hy'.trans (by
      have H : (n : ℝ) ≤ m := by exact_mod_cast hnm
      dsimp [radius]
      linarith)
    rw [hNv m y (hy ▸ Ioo_subset_Icc_self hs₀),hNv n y (hy ▸ Ioo_subset_Icc_self hs₀),hy,
      hV₀ _ (hn m),hV₀ _ (hn n),
      cylinderTruncate_inside (lt_of_lt_of_le zero_lt_one (hn m)) _ _ hy'',
      cylinderTruncate_inside (lt_of_lt_of_le zero_lt_one (hn n)) _ _ hy']
  obtain ⟨U,hUs,hU,hg⟩ := patch_stable_cylinder s isOpen_Ioo (fun n => V (radius n))
    (fun n => (hVs _ (hn n)).mono (Set.prod_mono hs Subset.rfl)) hstable
  refine ⟨radius,U,hn,hUs,?_,?_,?_,hU,hg⟩
  · intro x
    obtain ⟨n,hnx⟩ := exists_nat_gt |x.1|
    rw [hU n 0 hs₀ x hnx,hV₀ _ (hn n),
      cylinderTruncate_inside (lt_of_lt_of_le zero_lt_one (hn n)) _ _]
    exact hnx.le.trans (by dsimp [radius]; linarith [mul_nonneg hν hτ.le])
  · intro t ht x
    obtain ⟨n,hnx⟩ := exists_nat_gt |x.1|
    rw [hU n t ht x hnx]
    exact hVa _ (hn n) _ (hs ht) _
  · intro t ht x
    obtain ⟨n,hnx⟩ := exists_nat_gt |x 0|
    have h := hg t ht x n hnx
    rw [h.fderiv_eq]
    change (_ + ∑ j : Fin 3, (Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j (U (t,cover3 x)) _ = 0)
    rw [hU n t ht (cover3 x) hnx]
    exact hVe _ (hn n) t (hs ht) x

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.actual_finite_patch

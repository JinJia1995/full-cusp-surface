import Strip
import Mathlib.MeasureTheory.Group.Integral

/-!
# Moving one period of a rectangular cell

Periodicity almost everywhere suffices for integrals of weak derivatives.
For two starting points `u ≤ v` and a period `p`, split the longer interval
`(u,v+p]` at `u+p` and at `v`. Translation by one period identifies the two
pieces of length `v-u`.
-/

namespace Cusp.Cartesian

open MeasureTheory Set Strip

variable {n : ℕ}

/-- One may choose the starting point of a full period in coordinate `j`
independently of all other sides of the box. -/
theorem periodic_integral (a b : Point n) (j : Fin (n+1)) (s : ℝ)
    (hp : 0 < b j - a j) (g : Point n → ℝ) (hg : LocallyIntegrable g volume)
    (per : ∀ᵐ x ∂volume, g (x + (b j - a j) • (Pi.single j 1 : Point n)) = g x) :
    (∫ x in Icc a b, g x) =
      ∫ x in Icc (Function.update a j s) (Function.update b j (s + (b j - a j))), g x := by
  let p := b j - a j
  let d := p • (Pi.single j 1 : Point n)
  let S (u v : ℝ) := univ.pi (fun i => Ioc (Function.update a j u i) (Function.update b j v i))
  let F (u v : ℝ) := ∫ x in S u v, g x
  have meas (u v : ℝ) : MeasurableSet (S u v) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have int (u v : ℝ) : IntegrableOn g (S u v) volume := by
    apply (hg.integrableOn_isCompact
      (isCompact_Icc (a := Function.update a j u) (b := Function.update b j v))).mono_set
    intro x hx
    exact ⟨fun i => (mem_univ_pi.mp hx i).1.le, fun i => (mem_univ_pi.mp hx i).2⟩
  have mem (x : Point n) (u v : ℝ) :
      x ∈ S u v ↔ x j ∈ Ioc u v ∧ ∀ i, i ≠ j → x i ∈ Ioc (a i) (b i) := by
    unfold S
    rw [mem_univ_pi]
    constructor
    · intro h
      exact ⟨by simpa only [Function.update_self] using h j,
        fun i hi => by simpa only [Function.update_of_ne hi] using h i⟩
    · rintro ⟨hj, ht⟩ i
      by_cases hi : i = j
      · subst i
        simpa only [Function.update_self] using hj
      · simpa only [Function.update_of_ne hi] using ht i hi
  have split (u v w : ℝ) (h₁ : u ≤ v) (h₂ : v ≤ w) : F u w = F u v + F v w := by
    have union : S u w = S u v ∪ S v w := by
      ext x
      rw [mem_union, mem, mem, mem, ← Ioc_union_Ioc_eq_Ioc h₁ h₂, mem_union, or_and_right]
    have dis : Disjoint (S u v) (S v w) := by
      refine disjoint_left.mpr fun x h k => ?_
      exact (not_lt_of_ge ((mem x u v).mp h).1.2) ((mem x v w).mp k).1.1
    unfold F
    rw [union, setIntegral_union dis (meas v w) (int u v) (int v w)]
  have shift (x : Point n) (u v : ℝ) : x + d ∈ S (u + p) (v + p) ↔ x ∈ S u v := by
    rw [mem, mem]
    refine and_congr ?_ (forall_congr' fun i => imp_congr_right fun hi => ?_)
    · simp only [d, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        mem_Ioc, add_lt_add_iff_right, add_le_add_iff_right]
    · simp only [d, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, add_zero]
  have tr (u v : ℝ) : F (u + p) (v + p) = F u v := by
    unfold F
    rw [← integral_indicator (meas (u + p) (v + p)), ← integral_add_right_eq_self _ d,
      ← integral_indicator (meas u v)]
    apply integral_congr_ae
    filter_upwards [per] with x hx
    by_cases h : x ∈ S u v
    · rw [indicator_of_mem ((shift x u v).mpr h), indicator_of_mem h]
      exact hx
    · simp only [indicator_of_not_mem (mt (shift x u v).mp h), indicator_of_not_mem h]
  have eq (u v : ℝ) (h : u ≤ v) : F u (u + p) = F v (v + p) := by
    linarith only [split u (u + p) (v + p) (le_add_of_nonneg_right hp.le) (add_le_add_right h p),
      split u v (v + p) h (le_add_of_nonneg_right hp.le), tr u v]
  have closed (u v : ℝ) :
      (∫ x in Icc (Function.update a j u) (Function.update b j v), g x) = F u v := by
    unfold F S
    rw [volume_pi, ← setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc]
  have result : F (a j) (a j + p) = F s (s + p) := by
    rcases le_total (a j) s with h | h
    · exact eq _ _ h
    · exact (eq _ _ h).symm
  rw [← closed, ← closed, show a j + p = b j by unfold p; ring,
    Function.update_eq_self, Function.update_eq_self] at result
  exact result

end Cusp.Cartesian

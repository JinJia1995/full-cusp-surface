import PlaneMinimum

/-!
# Cubic growth of the limiting position

We subtract a cubic with derivative equal to the lower or upper
quadratic bound. The mean value theorem applies before taking the
limit. Uniform convergence of the spacing controls the error even
though the intermediate point depends on the member of the family.
-/
namespace Cusp.SimpleWave
open Set Filter
open scoped Topology

set_option maxHeartbeats 2000000 in
theorem fiber_cubic {α : Type*} {L : Filter α} [L.NeBot] {p j : α → ℝ → ℝ}
    {P G : ℝ → ℝ} {a r c C : ℝ} (ha : |a| < r) (hc : 0 < c)
    (lim : ∀ x ∈ Icc (-r) r, Tendsto (fun s => p s x) L (𝓝 (P x)))
    (uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in L, ∀ x ∈ Icc (-r) r, |j s x - G x| < ε)
    (der : ∀ᶠ s in L, ∀ x ∈ Icc (-r) r, HasDerivAt (p s) (j s x) x)
    (bounds : ∀ x ∈ Icc (-r) r, c*(x-a)^2 ≤ G x ∧ G x ≤ C*(x-a)^2) :
    ∀ x ∈ Icc (-r) r, c/3*|x-a|^3 ≤ |P x-P a| ∧ |P x-P a| ≤ C/3*|x-a|^3 := by
  have step (x y : ℝ) (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r) (hxy : x < y) :
      c/3*((y-a)^3-(x-a)^3) ≤ P y-P x ∧ P y-P x ≤ C/3*((y-a)^3-(x-a)^3) := by
    have sub : Icc x y ⊆ Icc (-r) r := Icc_subset_Icc hx.1 hy.2
    have width := sub_pos.mpr hxy
    have approx (ε : ℝ) (he : 0 < ε) :
        ∀ᶠ s in L, c/3*((y-a)^3-(x-a)^3) ≤ p s y-p s x + ε ∧
          p s y-p s x ≤ C/3*((y-a)^3-(x-a)^3) + ε := by
      filter_upwards [der,uniform (ε/(y-x)) (div_pos he width)] with s hs near
      have secant (d : ℝ) : ∃ z ∈ Icc (-r) r,
          p s y-p s x-d/3*((y-a)^3-(x-a)^3) = (j s z-d*(z-a)^2)*(y-x) := by
        let f (z : ℝ) := p s z - d/3*(z-a)^3
        let g (z : ℝ) := j s z - d*(z-a)^2
        have df (z : ℝ) (hz : z ∈ Icc x y) : HasDerivAt f (g z) z := by
          have hd := (hs z (sub hz)).sub
            ((((hasDerivAt_id' z).sub_const a).pow 3).const_mul (d/3))
          convert hd using 1
          dsimp [g]
          norm_num
          ring
        obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope f g hxy
          (HasDerivAt.continuousOn df) (fun u hu => df u (Ioo_subset_Icc_self hu))
        refine ⟨z,sub (Ioo_subset_Icc_self hz),?_⟩
        have h := (eq_div_iff width.ne').mp eq
        dsimp [f,g] at h
        linarith only [h]
      constructor
      · obtain ⟨z,hz,eq⟩ := secant c
        have err : -(j s z-c*(z-a)^2) ≤ ε/(y-x) := by
          linarith only [(abs_lt.mp (near z hz)).1,(bounds z hz).1]
        linarith only [eq,(le_div_iff₀ width).mp err]
      · obtain ⟨z,hz,eq⟩ := secant C
        have err : j s z-C*(z-a)^2 ≤ ε/(y-x) := by
          linarith only [(abs_lt.mp (near z hz)).2,(bounds z hz).2]
        linarith only [eq,(le_div_iff₀ width).mp err]
    have hlim := (lim y hy).sub (lim x hx)
    constructor
    · apply le_of_forall_pos_le_add
      intro ε he
      exact ge_of_tendsto (hlim.add (tendsto_const_nhds (x := ε)))
        ((approx ε he).mono fun _ h => h.1)
    · apply le_of_forall_pos_le_add
      intro ε he
      exact le_of_tendsto hlim ((approx ε he).mono fun _ h => h.2)
  have ha' : a ∈ Icc (-r) r := abs_le.mp ha.le
  intro x hx
  rcases lt_trichotomy x a with h|h|h
  · have b := step x a hx ha' h
    rw [show (a-a)^3-(x-a)^3 = (a-x)^3 by ring] at b
    have pos : 0 ≤ P a-P x :=
      (mul_nonneg (div_nonneg hc.le (by norm_num : (0:ℝ) ≤ 3))
        (pow_nonneg (sub_nonneg.mpr h.le) 3)).trans b.1
    rw [abs_sub_comm x a,abs_of_pos (sub_pos.mpr h),abs_sub_comm (P x) (P a),abs_of_nonneg pos]
    exact b
  · simp [h]
  · have b := step a x ha' hx h
    rw [show (x-a)^3-(a-a)^3 = (x-a)^3 by ring] at b
    have pos : 0 ≤ P x-P a :=
      (mul_nonneg (div_nonneg hc.le (by norm_num : (0:ℝ) ≤ 3))
        (pow_nonneg (sub_nonneg.mpr h.le) 3)).trans b.1
    rw [abs_of_pos (sub_pos.mpr h),abs_of_nonneg pos]
    exact b

end Cusp.SimpleWave

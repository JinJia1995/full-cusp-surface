import MHDFourCusp.Smoothing
import MHDFourCusp.InitialTest

/-!
# A smooth common upper graph through the prescribed heights

The construction needs only the pairwise strict margins, so it also
applies to the corrected centers. A common additive time shift leaves
the separation test unchanged.
-/

set_option autoImplicit false
namespace MHDFourCusp.PlaneRoof
open Set Filter
open scoped ContDiff Topology
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι] {T X : ι → ℝ} {r b L : ℝ}

def Separated (T X : ι → ℝ) : Prop := ∀ i j, i ≠ j → 2 * |T i - T j| < |X i - X j|

omit [Nonempty ι] in
theorem radius (h : Separated T X) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → 2 * |T i - T j| + 2*r < |X i - X j| := by
  have h' : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2 * |T i - T j| + 2*r < |X i - X j| := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    have A : Tendsto (fun r : ℝ => 2 * |T i - T j| + 2*r) (𝓝[>] 0)
        (𝓝 (2 * |T i - T j|)) := by
      simpa using ((continuous_const.add (continuous_const.mul continuous_id) :
        Continuous (fun r : ℝ => 2 * |T i - T j| + 2*r)).continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto
    exact (A.eventually (gt_mem_nhds (h i j hij))).mono fun _ hlt _ => hlt
  exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and h').exists

def tent (t x r z : ℝ) := t - max (|z-x| - r) 0 / 2

def raw (T X : ι → ℝ) (b r z : ℝ) :=
  max b (Finset.univ.sup' Finset.univ_nonempty (fun i => tent (T i) (X i) r z))

theorem tent_slope (t x r z w : ℝ) : tent t x r z - tent t x r w ≤ 1/2 * |z-w| := by
  have h : |w - x| ≤ |z-w| + |z-x| := by
    rw [abs_sub_comm z w]
    exact abs_sub_le w z x
  unfold tent
  have he : max (|w-x|-r) 0 ≤ |z-w| + max (|z-x|-r) 0 :=
    max_le (by linarith [le_max_left (|z-x|-r) (0:ℝ)])
      (add_nonneg (abs_nonneg _) (le_max_right _ _))
  linarith

theorem raw_slope (T X : ι → ℝ) (b r z w : ℝ) :
    raw T X b r z - raw T X b r w ≤ 1/2 * |z-w| := by
  apply sub_le_iff_le_add.mpr
  have hb : b ≤ raw T X b r w := le_max_left _ _
  apply max_le (le_add_of_nonneg_of_le (by positivity) hb)
  rw [Finset.sup'_le_iff]
  intro i hi
  have h : tent (T i) (X i) r w ≤ raw T X b r w :=
    (Finset.le_sup' (fun j => tent (T j) (X j) r w) hi).trans (le_max_right _ _)
  linarith [tent_slope (T i) (X i) r z w]

theorem raw_continuous (T X : ι → ℝ) (b r : ℝ) : Continuous (raw T X b r) := by
  apply LipschitzWith.continuous (K := 1/2)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro p q
  rw [Real.dist_eq, Real.dist_eq]
  norm_num
  exact abs_sub_le_iff.mpr ⟨raw_slope T X b r p q,
    (abs_sub_comm q p) ▸ raw_slope T X b r q p⟩

theorem raw_bounds (X : ι → ℝ) (r : ℝ) (hb : ∀ i, b ≤ T i) (hm : ∀ i, T i ≤ L) (z : ℝ) :
    b ≤ raw T X b r z ∧ raw T X b r z ≤ L := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  refine ⟨le_max_left _ _, max_le ((hb a).trans (hm a)) ?_⟩
  rw [Finset.sup'_le_iff]
  intro i _
  exact (sub_le_self _ (div_nonneg (le_max_right _ _) (by norm_num))).trans (hm i)

theorem raw_plateau (hb : ∀ i, b ≤ T i)
    (gap : ∀ i j, i ≠ j → 2 * |T i - T j| + 2*r < |X i - X j|)
    (i : ι) {z : ℝ} (hz : |z - X i| ≤ r) : raw T X b r z = T i := by
  have ht : tent (T i) (X i) r z = T i := by
    rw [tent, max_eq_right (sub_nonpos.mpr hz), zero_div, sub_zero]
  refine le_antisymm (max_le (hb i) ?_) ?_
  · rw [Finset.sup'_le_iff]
    intro j _
    by_cases h : i = j
    · subst j; exact ht.le
    have htri := abs_sub_le (X i) z (X j)
    rw [abs_sub_comm (X i) z] at htri
    have hlt := gap i j h
    unfold tent
    linarith [neg_le_abs (T i - T j), le_max_left (|z-X j|-r) (0:ℝ)]
  · exact ht.ge.trans ((Finset.le_sup' (fun j => tent (T j) (X j) r z)
      (Finset.mem_univ i)).trans (le_max_right _ _))

theorem raw_tail (T X : ι → ℝ) (b r : ℝ) :
    ∃ D, ∀ z : ℝ, D ≤ |z| → raw T X b r z = b := by
  obtain ⟨D,hD⟩ := Finite.exists_le (fun i => |X i| + r + 2*(T i - b))
  refine ⟨D, fun z hz => max_eq_left ?_⟩
  rw [Finset.sup'_le_iff]
  intro i _
  have h := abs_sub_le z (X i) 0
  rw [sub_zero, sub_zero] at h
  unfold tent
  linarith [le_max_left (|z-X i|-r) (0:ℝ), hD i]

structure Graph (T X : ι → ℝ) (b L r : ℝ) (R : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ R
  bounds : ∀ z, b ≤ R z ∧ R z ≤ L
  slope : ∀ z w, R z - R w ≤ 1/2 * |z-w|
  plateau : ∀ i z, |z-X i| ≤ r → R z = T i
  tail : ∃ D, ∀ z, D ≤ |z| → R z = b

theorem smooth_graph (hr : 0 < r) (gap : ∀ i j, i ≠ j → 2 * |T i - T j| + 2*r < |X i - X j|)
    (hb : ∀ i, b ≤ T i) (hm : ∀ i, T i ≤ L) :
    ∃ R, Graph T X b L (r/2) R := by
  let φ : Smoothing.Kernel := ⟨r/8, r/4, by linarith, by linarith⟩
  have hc := raw_continuous T X b r
  refine ⟨Smoothing.average φ (raw T X b r),
    Smoothing.smooth φ hc, Smoothing.bounds φ hc (raw_bounds X r hb hm),
    Smoothing.slope φ hc (raw_slope T X b r), ?_, ?_⟩
  · intro i z hz
    apply Smoothing.flat
    intro y hy
    change |y-z| < r/4 at hy
    apply raw_plateau hb gap
    linarith [abs_sub_le y z (X i)]
  · obtain ⟨D,hD⟩ := raw_tail T X b r
    refine ⟨D+r/4,fun z hz => ?_⟩
    apply Smoothing.flat
    intro y hy
    change |y-z| < r/4 at hy
    have ht := abs_sub_le z y 0
    rw [sub_zero, sub_zero, abs_sub_comm z y] at ht
    exact hD _ (by linarith)

theorem exists_graph (h : Separated T X) (hb : ∀ i, b ≤ T i) (hm : ∀ i, T i ≤ L) :
    ∃ r, 0 < r ∧ ∃ R, Graph T X b L r R := by
  obtain ⟨r,hr,gap⟩ := radius h
  exact ⟨r/2, by positivity, smooth_graph hr gap hb hm⟩

end
end MHDFourCusp.PlaneRoof

import MHDFourCusp.PlaneRoof
import MHDFourCusp.TiltedContactBump

/-!
# A smooth graph with spare slope

First stretch the prescribed times by a common factor greater than
one. The strict finite inequalities persist. Scaling the graph back
leaves room for a smooth downward perturbation that fixes just one
longitude. This will give regularity also at noncontact face points.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open MHDFourCusp.Cauchy.CuspRoof (peak peak_zero peak_bounds peak_price peak_strict
  peak_out peak_smooth)
open scoped ContDiff

variable {t x : Family → ℝ} {W l L : ℝ} {R : ℝ → ℝ}

def Margin (R : ℝ → ℝ) : Prop :=
  ∃ k ∈ Ico (0:ℝ) (1/2), ∀ y z, R y - R z ≤ k*|y-z|

theorem margin_graph (hw : 0 < W)
    (gap : ∀ i j, i ≠ j → 2*|t i-t j| + 4*W < |x i-x j|)
    (low : ∀ i, l ≤ t i) (high : ∀ i, t i ≤ L) :
    ∃ R, PlaneRoof.Graph t x l L W R ∧ Margin R := by
  letI : Nonempty Family := ⟨.leftFast⟩
  have near : ∀ᶠ c in 𝓝[>] (1:ℝ), ∀ i j, i ≠ j →
      2*|c*t i-c*t j| + 2*(2*W) < |x i-x j| := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have h : ContinuousAt (fun c : ℝ => 2*|c*t i-c*t j| + 2*(2*W)) 1 := by fun_prop
    have lt := h.eventually_lt (continuousAt_const (y := |x i-x j|)) (by
      simp only [one_mul]
      linarith only [gap i j hij])
    exact (lt.filter_mono nhdsWithin_le_nhds).mono fun _ e _ => e
  obtain ⟨c,hc',choose⟩ := ((show ∀ᶠ c in 𝓝[>] (1:ℝ), 1 < c from self_mem_nhdsWithin).and near).exists
  have hc := zero_lt_one.trans hc'
  obtain ⟨G,h⟩ := PlaneRoof.smooth_graph (T := fun i => c*t i) (X := x)
    (show 0 < 2*W by positivity) choose (fun i => mul_le_mul_of_nonneg_left (low i) hc.le)
    (fun i => mul_le_mul_of_nonneg_left (high i) hc.le)
  let k := (1/2:ℝ)/c
  have hk : k ∈ Ico (0:ℝ) (1/2) := ⟨by unfold k; positivity,div_lt_self (by norm_num) hc'⟩
  have slope (y z) : G y/c-G z/c ≤ k*|y-z| := by
    rw [← sub_div,show k*|y-z| = (1/2*|y-z|)/c by unfold k; ring]
    exact div_le_div_of_nonneg_right (h.slope y z) hc.le
  refine ⟨fun y => G y/c,⟨h.smooth.div_const c,?_,?_,?_,?_⟩,k,hk,slope⟩
  · intro y
    exact ⟨(le_div_iff₀' hc).mpr (h.bounds y).1,(div_le_iff₀' hc).mpr (h.bounds y).2⟩
  · exact fun y z => (slope y z).trans (mul_le_mul_of_nonneg_right hk.2.le (abs_nonneg _))
  · intro i y hy
    rw [h.plateau i y (by rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]),
      mul_div_cancel_left₀ _ hc.ne']
  · obtain ⟨D,tail⟩ := h.tail
    exact ⟨D,fun y hy => by rw [tail _ hy,mul_div_cancel_left₀ _ hc.ne']⟩

theorem Margin.lower_at (h : Margin R) (reg : PlaneRoof.Graph t x l L W R)
    (hl : 0 < l) (y : ℝ) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ v w, G v-G w ≤ 1/2*|v-w|) ∧ (∀ z, 0 < G z) ∧
      (∃ D c, ∀ z, D ≤ |z| → G z = c) ∧ (∀ z, G z ≤ R z) ∧
      G y = R y ∧ ∀ z, z ≠ y → G z < R z := by
  obtain ⟨k,⟨_,hk⟩,slope⟩ := h
  obtain ⟨M,hM,lip⟩ := peak_price
  have small : ∀ᶠ d in 𝓝 (0:ℝ), k+d*M < 1/2 :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually_lt
      continuousAt_const (by simpa using hk)
  obtain ⟨d,hd,fee⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 l from Ioo_mem_nhdsGT hl).and
    (small.filter_mono nhdsWithin_le_nhds)).exists
  let G := fun z => R z-d+d*peak (z-y)
  have pos : 0 < d := hd.1
  refine ⟨G,(reg.smooth.sub contDiff_const).add
    (contDiff_const.mul (peak_smooth.comp (contDiff_id.sub contDiff_const))),?_,?_,?_,?_,?_,?_⟩
  · intro v w
    have le := (le_abs_self _).trans (lip (v-y) (w-y))
    rw [sub_sub_sub_cancel_right] at le
    unfold G
    linarith only [slope v w,mul_le_mul_of_nonneg_left le pos.le,
      mul_le_mul_of_nonneg_right fee.le (abs_nonneg (v-w))]
  · intro z
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (hd.2.trans_le (reg.bounds z).1))
      (mul_nonneg pos.le (peak_bounds _).1)
  · obtain ⟨D,tail⟩ := reg.tail
    refine ⟨max D (1+|y|),l-d,?_⟩
    intro z hz
    have out : 1 ≤ |z-y| := by
      linarith only [abs_sub_abs_le_abs_sub z y,(max_le_iff.mp hz).2]
    simp [G,tail z (max_le_iff.mp hz).1,peak_out out]
  · intro z
    unfold G
    linarith only [mul_le_mul_of_nonneg_left (peak_bounds (z-y)).2 pos.le]
  · simp [G,peak_zero]
  · intro z hne
    unfold G
    linarith only [mul_lt_mul_of_pos_left (peak_strict (sub_ne_zero.mpr hne)) pos]

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.margin_graph
#print axioms MHDFourCusp.MHD.General.Margin.lower_at

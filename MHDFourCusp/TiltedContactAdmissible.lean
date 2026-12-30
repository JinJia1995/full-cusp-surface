import MHDFourCusp.TiltedContactSlope

/-!
# Combining four perturbations of a plane graph under a single speed bound
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6800
noncomputable section
namespace MHDFourCusp.Cauchy.CuspRoof
open Cusp Cartesian FullAtlas Set Filter Topology

theorem one {P W C : ℝ} (hP : 0 < P) (hW : 0 < W) (hC : 0 < C) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {S X : Y 2 → ℝ} {hi : ℝ},
      hi ≤ 2*ε^50 → (∀ y, 0 < S y ∧ S y ≤ hi) →
      (∀ y z, |S y-S z| ≤ 4*(ε*P)*hi*‖y-z‖) →
      ContDiff ℝ 10 X → (∀ y, ‖fderiv ℝ X y‖ ≤ C*ε) →
      ∀ p q, top (lift (ε^50) (W*ε^6) S X) p - top (lift (ε^50) (W*ε^6) S X) q ≤
        1/64*dist p q := by
  obtain ⟨L,hL,lip⟩ := peak_price
  filter_upwards [price_small P L C hW,Ioo_mem_nhdsGT zero_lt_one] with ε small he
  intro S X hi bound time slope sx price p q
  have hε : 0 < ε := he.1
  refine le_trans (lift_price (h := ε^50) (w := W*ε^6) (by positivity) (by positivity) hL lip
    hC.le (show 0 ≤ 8*P*ε^51 by positivity)
    (fun y => ⟨(time y).1,(time y).2.trans bound⟩) ?_ ?_ p q)
    (mul_le_mul_of_nonneg_right small dist_nonneg)
  · intro y z
    refine (slope y z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left bound (show 0 ≤ 4*(ε*P) by positivity)).trans_eq (by ring)
  · exact price_of_deriv sx fun y => (price y).trans (mul_le_of_le_one_right hC.le he.2.le)

theorem admissible {B : ℝ → ℝ} {h : ℝ} {w : Family → ℝ} {S X : SurfaceData}
    (hh : 0 < h) (base : ∀ x, 2*h < B x) (price : PlaneFlow.Slope B)
    (pos : ∀ i y, 0 < S i y)
    (perS : ∀ i j y, S i (Terminal.turn j y) = S i y)
    (perX : ∀ i j y, X i (Terminal.turn j y) = X i y)
    (slopes : ∀ i p q, top (lift h (w i) (S i) (X i)) p -
      top (lift h (w i) (S i) (X i)) q ≤ 1/64*dist p q) :
    Admissible (roof B h w S X) := by
  refine ⟨positive hh base pos, periodic B h w perS perX, ?_⟩
  intro p q
  have base_slope := (price (longitudinal 2 p) (longitudinal 2 q)).trans
    (mul_le_mul_of_nonneg_left (section_dist p q).1 (by norm_num))
  have sum_slope := Finset.sum_le_sum (s := Finset.univ) (fun i _ => slopes i p q)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card Family = 4 by decide,nsmul_eq_mul] at sum_slope
  unfold top roof
  unfold top at sum_slope
  push_cast at sum_slope
  linarith only [sum_slope, base_slope]

end MHDFourCusp.Cauchy.CuspRoof
end
#print axioms MHDFourCusp.Cauchy.CuspRoof.one
#print axioms MHDFourCusp.Cauchy.CuspRoof.admissible

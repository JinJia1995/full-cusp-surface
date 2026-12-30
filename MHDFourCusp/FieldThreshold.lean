import MHDFourCusp.FieldOrders

/-!
# The common threshold for all field and drift tests
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

theorem order_threshold {M K C δ H e : ℝ} (hm : 0 < M) (hk : 0 < K)
    (hc : 0 < C) (hd : 0 < δ) (hh : 0 < H) (he : 0 < e) :
    ∃ e' > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) e', ε < e ∧
      (∀ m ≤ M, 32*m*K*ε < δ) ∧ C*ε < δ ∧ 2*K*ε < δ ∧ 2*K*ε < 2*H := by
  refine ⟨min e (min (δ/(32*M*K)) (min (δ/C) (min (δ/(2*K)) (2*H/(2*K))))),
    by positivity,?_⟩
  intro ε hε
  have h := hε.2
  simp only [lt_min_iff,lt_div_iff₀ (show 0 < 32*M*K by positivity),
    lt_div_iff₀ hc,lt_div_iff₀ (show 0 < 2*K by positivity)] at h
  obtain ⟨l,r,c,u,v⟩ := h
  refine ⟨l,?_,by linarith only [c],by linarith only [u],by linarith only [v]⟩
  intro m le
  linarith only [r,mul_le_mul_of_nonneg_right le (mul_pos hk hε.1).le]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.order_threshold

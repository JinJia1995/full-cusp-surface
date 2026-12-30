import MHDFourCusp.OrderResolution

/-!
# Propagation of uniform errors through the two gap inequalities
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

variable {A B α β u v C ε δ : ℝ}

theorem gap_error (hu : |u - (A/ε+α)| ≤ C*ε) (hv : |v - (B/ε+β)| ≤ C*ε) :
    |(v-u) - ((B-A)/ε+β-α)| ≤ 2*C*ε := by
  rw [abs_le,sub_div]
  rw [abs_le] at hu hv
  constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2]

theorem gap_bound (he : 0 < ε)
    (hu : |u - (A/ε+α)| ≤ C*ε) (hv : |v - (B/ε+β)| ≤ C*ε)
    (h : ε * (α-β+2*C*ε) < δ) :
    (B-A-δ)/ε < v-u := by
  have fee := (abs_le.mp (gap_error hu hv)).1
  have low : α-β+2*C*ε < δ/ε := (lt_div_iff₀' he).mpr h
  rw [sub_div]
  linarith only [fee,low]

theorem place_error (i : Family) (a : ℝ)
    (ht : |u - (A/ε+α)| ≤ C*ε) (hx : |v - (i.c*u+a)| ≤ C*ε) :
    |v - (i.c*A/ε+(i.c*α+a))| ≤ 3*C*ε := by
  have bound : |i.c| ≤ 2 := by linarith only [speed_bound i]
  have e := mul_le_mul bound ht (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  rw [← abs_mul] at e
  calc
    _ = |(v-(i.c*u+a)) + i.c*(u-(A/ε+α))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hx,e])

theorem earlier_by {a b : ℝ} (ha : Band a) (hb : Band b)
    (hd : 0 < δ) (h : δ ≤ b-a) :
    1/b + δ/2 ≤ 1/a := by
  have hu := mul_le_mul ha.2 hb.2 hb.pos.le (by norm_num : (0:ℝ) ≤ 21/20)
  have hp : a * b ≤ 2 := by linarith
  have pa := ha.pos
  have pb := hb.pos
  rw [← le_sub_iff_add_le',div_sub_div _ _ pa.ne' pb.ne',
    div_le_div_iff₀ (by norm_num) (mul_pos pa pb)]
  linarith only [h,mul_le_mul_of_nonneg_left hp hd.le]

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.gap_error
#print axioms MHDFourCusp.MHD.General.Prescribed.gap_bound
#print axioms MHDFourCusp.MHD.General.Prescribed.place_error
#print axioms MHDFourCusp.MHD.General.Prescribed.earlier_by

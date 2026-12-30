import MHDFourCusp.FieldSigma
import MHDFourCusp.FieldEntries

/-!
# Rational control of every off-diagonal integral
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {V : ℝ → ℝ} {q b : ℝ}
variable {i j k : Family} {x u : ℝ} {l r a : ℤ}

theorem Milli.absolute (h : Milli x l r) (ha : -a ≤ l) (hb : r ≤ a) :
    |x| ≤ a/1000 := by
  have hl : -(a : ℝ) ≤ l := by exact_mod_cast ha
  have hr : (r : ℝ) ≤ a := by exact_mod_cast hb
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,hl,hr]

theorem Shape.weighted (h : Shape V q) (hu : 0 < u)
    (hg : u ≤ Δ b i j) (hz : Milli (Z b i j k) l r)
    (ha : -a ≤ l) (hb : r ≤ a) :
    |Z b i j k * crossing V q b i j k / strength V q| ≤
      (a : ℝ) / (1000*u) * tail V q := by
  have hm := h.amplitude
  have hT := tail_nonneg V q
  have he := hz.absolute ha hb
  have hd := (h.cross_bound (hu.trans_le hg) k).trans
    (div_le_div_of_nonneg_left (mul_nonneg hm.le hT) hu hg)
  rw [abs_div,abs_of_pos hm,abs_mul]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul he hd (abs_nonneg _) ((abs_nonneg _).trans he)) hm.le).trans ?_
  apply le_of_eq
  field_simp
  ring

def ff : ℝ := 325830/100000
def fs : ℝ := 225800/100000
def ss : ℝ := 125770/100000

theorem gap_ff : ff ≤ Δ b₀ .rightFast .leftFast := by
  rw [Δ,fast_c critical_mem rfl,fast_c critical_mem rfl]
  norm_num [Family.sign,ff]
  linarith only [narrow_fast.1]

theorem gap_fs : fs ≤ Δ b₀ .rightFast .leftSlow := by
  rw [Δ,fast_c critical_mem rfl,slow_c critical_mem rfl]
  norm_num [Family.sign,fs]
  linarith only [narrow_fast.1,narrow_slow.1]

theorem gap_sf : fs ≤ Δ b₀ .rightSlow .leftFast := by
  rw [Δ,slow_c critical_mem rfl,fast_c critical_mem rfl]
  norm_num [Family.sign,fs]
  linarith only [narrow_fast.1,narrow_slow.1]

theorem gap_ss : ss ≤ Δ b₀ .rightSlow .leftSlow := by
  rw [Δ,slow_c critical_mem rfl,slow_c critical_mem rfl]
  norm_num [Family.sign,ss]
  linarith only [narrow_slow.1]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Milli.absolute
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.weighted
#print axioms MHDFourCusp.MHD.General.SingleBump.gap_ff
#print axioms MHDFourCusp.MHD.General.SingleBump.gap_fs
#print axioms MHDFourCusp.MHD.General.SingleBump.gap_sf
#print axioms MHDFourCusp.MHD.General.SingleBump.gap_ss

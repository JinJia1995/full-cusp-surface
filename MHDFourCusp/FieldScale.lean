import MHDFourCusp.FieldNormalized

/-!
# Converting the time shift to the longitudinal field b
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Bump (ψ q)
open MeasureTheory

theorem critical_rates : Hs b₀ = Hf b₀ := by
  have e := time_difference critical_mem (show (0:ℝ) < 1 by norm_num)
  rw [critical_sq,root_zero,_root_.zero_div,one_mul,one_mul,one_div,one_div] at e
  exact inv_injective (sub_eq_zero.mp e).symm

theorem critical_weight :
    Hf b₀ = A b₀ .rightFast .rightFast .rightFast * proj b₀ .rightFast := by
  rw [← genuine_A critical_mem,proj,← mul_div_assoc,mul_one,genuine_weight critical_mem,
    weight_fast _ rfl,show Family.rightFast.sign = 1 by rfl,one_mul]

def conversion := commonTime ψ q * ψ q / coefficient b₀ (strength ψ q)

theorem conversion_eq :
    conversion =
      144*(r b₀+1/r b₀)^3 * (Hf b₀)^2 * ψ q /
        (b₀*(192*d₀^2-128*d₀+272)) := by
  have hm := bump.amplitude
  have hp := Hf_pos critical_mem
  have hk : 0 < 192*d₀^2-128*d₀+272 := by
    linarith only [sq_nonneg (d₀-1/3)]
  have hb := (mem_fields.mp critical_mem).1
  rw [conversion,coefficient,factor_center,commonTime,denominator,critical_rates,
    ← r_add critical_mem,div_div_eq_mul_div]
  field_simp
  ring

def criticalBox : Enclosure b₀ :=
  ⟨1024510000000,1024530000000,true,by
    intro _
    norm_num [grid]
    constructor <;> linarith only [critical_bounds.1,critical_bounds.2]⟩

def conversionBox : Enclosure conversion :=
  let r' : Enclosure (r b₀) := (wBox .rightFast).change (w_fast critical_mem rfl)
  let d : Enclosure d₀ := dBox.change critical_sq
  let H : Enclosure (Hf b₀) :=
    ((ABox .rightFast .rightFast .rightFast).mul (projBox .rightFast)).change critical_weight.symm
  let n : Enclosure (144:ℝ) := (natBox 144).change (by norm_num)
  let a : Enclosure (192:ℝ) := (natBox 192).change (by norm_num)
  let v : Enclosure (128:ℝ) := (natBox 128).change (by norm_num)
  let u : Enclosure (272:ℝ) := (natBox 272).change (by norm_num)
  let top := ((n.mul ((r'.add (oneBox.div r')).power 3)).mul H.sq).mul qBox.bump
  let bottom := criticalBox.mul (((a.mul d.sq).sub (v.mul d)).add u)
  (top.div bottom).change conversion_eq.symm

theorem conversion_bounds : 4382/100000 ≤ conversion ∧ conversion ≤ 4384/100000 := by
  have h := conversionBox.bounds (l := 43820000000) (u := 43840000000) (by decide +kernel)
  norm_num [grid] at h ⊢
  exact h

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.critical_rates
#print axioms MHDFourCusp.MHD.General.SingleBump.critical_weight
#print axioms MHDFourCusp.MHD.General.SingleBump.conversion_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.conversion_bounds

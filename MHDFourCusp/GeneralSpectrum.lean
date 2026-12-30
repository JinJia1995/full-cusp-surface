import MHDFourCusp.GeneralBackground
import Mathlib.Tactic.LinearCombination

/-!
# Physical normalization on the full interval of rest states

The columns, dual rows and genuine coefficients below are evaluated from
the actual eight-dimensional MHD symbol. In particular the factors in
the four-variable pressure block are obtained before projecting any profile.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set

/-- The fast and slow bands do not intersect, even after allowing
the full compact state neighborhood from `uniform_zone`. -/
theorem root_band (i : Family) {u : State} (hu : u ∈ zone) :
    (i.branch = 1 → (3/2:ℝ) < Real.sqrt (sqSpeed i u) ∧ Real.sqrt (sqSpeed i u) < 7/4) ∧
    (i.branch = -1 → (1/2:ℝ) < Real.sqrt (sqSpeed i u) ∧ Real.sqrt (sqSpeed i u) < 3/4) := by
  obtain ⟨hl,hh⟩ := hu.2.2.2.1 i
  have hp := sqSpeed_pos i hu.1
  constructor <;> intro h <;> norm_num [lower,upper,h] at hl hh <;>
    rw [Real.lt_sqrt (by norm_num),Real.sqrt_lt hp.le (by norm_num)] <;>
    constructor <;> linarith only [hl,hh]

theorem denominator_gap (i : Family) {u : State} (hu : u ∈ zone) :
    1/4 < |sqSpeed i u - alfven u| := by
  obtain ⟨hl,hh⟩ := hu.2.2.2.1 i
  obtain ⟨ha,hb⟩ := hu.2.2.1
  rcases i.branch_cases with h|h
  · norm_num [lower,h] at hl
    exact lt_of_lt_of_le (by linarith only [hl,hb]) (le_abs_self _)
  · norm_num [upper,h] at hh
    exact lt_of_lt_of_le (by linarith only [hh,ha]) (neg_le_abs _)

theorem signed_compression (i : Family) {u : State} (hu : u ∈ zone) :
    1/2 < Real.sqrt (sqSpeed i u) ∧ Real.sqrt (sqSpeed i u) < i.sign * genuine i u := by
  refine ⟨?_,genuine_direction i hu.1⟩
  rcases i.branch_cases with h|h
  · exact lt_trans (by norm_num) ((root_band i hu).1 h).1
  · exact ((root_band i hu).2 h).1

theorem characteristic_gap {i j : Family} (hne : i ≠ j) {u : State} (hu : u ∈ zone) :
    3/4 < |eigenvalue i u - eigenvalue j u| := by
  have h₁ := (signed_compression i hu).1
  have h₂ := (signed_compression j hu).1
  rw [eigenvalue,eigenvalue,add_sub_add_left_eq_sub,relSpeed,relSpeed]
  by_cases h : i.sign = j.sign
  · have hn : i.branch ≠ j.branch := by
      intro he
      cases i <;> cases j <;> norm_num [Family.sign,Family.branch] at h he hne
    have hs : |j.sign| = 1 := by rcases j.sign_cases with hk|hk <;> norm_num [hk]
    rw [h, ← mul_sub, abs_mul,hs,one_mul]
    rcases i.branch_cases with hi|hi
    · have hj := j.branch_cases.resolve_left (fun hj => hn (hi.trans hj.symm))
      exact lt_of_lt_of_le
        (by linarith only [((root_band i hu).1 hi).1,((root_band j hu).2 hj).2])
        (le_abs_self _)
    · have hj := j.branch_cases.resolve_right (fun hj => hn (hi.trans hj.symm))
      exact lt_of_lt_of_le
        (by linarith only [((root_band j hu).1 hj).1,((root_band i hu).2 hi).2])
        (neg_le_abs _)
  · rcases i.sign_cases with hi|hi
    · have hj := j.sign_cases.resolve_left (fun hj => h (hi.trans hj.symm))
      rw [hi,hj]
      exact lt_of_lt_of_le (by linarith only [h₁,h₂]) (le_abs_self _)
    · have hj := j.sign_cases.resolve_right (fun hj => h (hi.trans hj.symm))
      rw [hi,hj]
      exact lt_of_lt_of_le (by linarith only [h₁,h₂]) (neg_le_abs _)

/-- The two states may lie on different rays. Even their longitudinal
fields may belong to different members of the permitted interval. -/
theorem crossing_gap {i j : Family} (hij : i.index < j.index) {u z : State}
    (hu : u ∈ zone) (hz : z ∈ zone) :
    5/8 < eigenvalue j z - eigenvalue i u := by
  have hvu := (abs_lt.mp hu.2.2.2.2).2
  have hvz := (abs_lt.mp hz.2.2.2.2).1
  have huf := (root_band .leftFast hu).1 rfl
  have hus := (root_band .leftSlow hu).2 rfl
  have hur := (root_band .rightSlow hu).2 rfl
  have hzl := (root_band .leftSlow hz).2 rfl
  have hzs := (root_band .rightSlow hz).2 rfl
  have hzf := (root_band .rightFast hz).1 rfl
  cases i <;> cases j <;> norm_num [Family.index] at hij <;>
    simp only [eigenvalue,relSpeed,Family.sign] <;>
    linarith only [hvu,hvz,huf.1,hus.1,hur.2,hzl.2,hzs.1,hzf.1]

theorem transport_gap (i : Family) {u z : State} (hu : u ∈ zone) (hz : z ∈ zone) :
    7/16 < |eigenvalue i u - z (v 0)| := by
  have hvu := abs_lt.mp hu.2.2.2.2
  have hvz := abs_lt.mp hz.2.2.2.2
  have hr := (signed_compression i hu).1
  rw [eigenvalue,relSpeed]
  rcases i.sign_cases with h|h <;> rw [h]
  · exact lt_of_lt_of_le (by linarith only [hr,hvu.1,hvz.2]) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith only [hr,hvu.2,hvz.1]) (neg_le_abs _)

theorem alfven_gap (i : Family) {u z : State} (hu : u ∈ zone) (hz : z ∈ zone)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    1/16 < |eigenvalue i u - (z (v 0) + s * Real.sqrt (alfven z))| := by
  have hvu := abs_lt.mp hu.2.2.2.2
  have hvz := abs_lt.mp hz.2.2.2.2
  have h₁ : 7/8 < Real.sqrt (alfven z) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith only [hz.2.2.1.1]
  have h₂ : Real.sqrt (alfven z) < 9/8 := by
    rw [Real.sqrt_lt hz.1.2.1.le (by norm_num)]
    linarith only [hz.2.2.1.2]
  rw [eigenvalue,relSpeed,lt_abs]
  rcases i.branch_cases with h|h
  · have hf := ((root_band i hu).1 h).1
    rcases i.sign_cases with h'|h' <;> rcases hs with rfl|rfl <;> rw [h'] <;>
      first | left; linarith only [h₁,h₂,hf,hvu.1,hvz.2]
            | right; linarith only [h₁,h₂,hf,hvu.2,hvz.1]
  · have hf := (root_band i hu).2 h
    rcases i.sign_cases with h'|h' <;> rcases hs with rfl|rfl <;> rw [h'] <;>
      first | left; linarith only [h₁,hf.1,hf.2,hvu.1,hvz.2]
            | right; linarith only [h₁,hf.1,hf.2,hvu.2,hvz.1]

def c (b : ℝ) (i : Family) := eigenvalue i (background b)
def w (b : ℝ) (i : Family) := c b i^2 - 1

theorem c_eq (b : ℝ) (i : Family) : c b i = relSpeed i (background b) := by
  rw [c,eigenvalue,background_v,zero_add]

theorem c_ne (i : Family) {b : ℝ} (hb : b ∈ fields) : c b i ≠ 0 := by
  rw [c_eq]
  exact relSpeed_ne i (background_oblique hb)

theorem abs_c (i : Family) {b : ℝ} (hb : b ∈ fields) : |c b i| < 7/4 := by
  rw [c_eq,relSpeed,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    show |i.sign| = 1 by rcases i.sign_cases with h|h <;> norm_num [h],one_mul]
  rcases i.branch_cases with h|h
  · exact ((root_band i (background_mem hb)).1 h).2
  · exact lt_trans ((root_band i (background_mem hb)).2 h).2 (by norm_num)

theorem sq_c (i : Family) {b : ℝ} (hb : b ∈ fields) :
    c b i^2 = sqSpeed i (background b) := by
  rw [c_eq,relSpeed_sq i (background_oblique hb)]

theorem dispersion (i : Family) {b : ℝ} (hb : b ∈ fields) :
    w b i * (c b i^2 - b^2) = c b i^2 := by
  rw [w,sq_c i hb]
  simpa only [background_sound,background_alfven,background_tang,mul_one] using
    sqSpeed_eq i (background_oblique hb)

theorem w_relation (i : Family) {b : ℝ} (hb : b ∈ fields) :
    w b i ^ 2 - b^2*w b i = 1 := by
  have h := dispersion i hb
  unfold w at h ⊢
  linear_combination h

theorem column_slots (i : Family) {b : ℝ} (hb : b ∈ fields) :
    column i (background b) (v 1) = -(b*w b i)/c b i ∧
    column i (background b) (mag 1) = w b i := by
  have hden : c b i^2 - b^2 ≠ 0 := by
    rw [sq_c i hb,← background_alfven b]
    exact speed_gap i (background_oblique hb)
  have hf := dispersion i hb
  rw [column_v i _ (by decide : (1:Fin 3) ≠ 0),column_mag i _ (by decide : (1:Fin 3) ≠ 0),
    background_mag0,background_mag1,background_rho,background_alfven,
    ← sq_c i hb,← c_eq b i,one_mul,mul_one,mul_one]
  refine ⟨(div_eq_div_iff hden (c_ne i hb)).mpr ?_,(div_eq_iff hden).mpr hf.symm⟩
  calc
    _ = -b * c b i^2 := by ring
    _ = -b * (w b i * (c b i^2 - b^2)) := by rw [hf]
    _ = _ := by ring

theorem pressure_column (i : Family) {b : ℝ} (hb : b ∈ fields) :
    PlaneBlock.read (column i (background b)) =
      ![1,c b i,-(b*w b i)/c b i,w b i] := by
  obtain ⟨hv,hB⟩ := column_slots i hb
  rw [PlaneBlock.read_apply, column_p, column_v0, background_p,← c_eq b i,hv,hB]
  norm_num [gamma]

theorem metric_column (i : Family) {b : ℝ} (hb : b ∈ fields) (z : State) :
    metric (background b) (column i (background b)) z =
      z p + c b i*z (v 0) + (-(b*w b i)/c b i)*z (v 1) + w b i*z (mag 1) := by
  obtain ⟨hv,hB⟩ := column_slots i hb
  have hz := (PlaneBlock.mem_tangent _).mp (PlaneBlock.column_mem i (background_mag2 b))
  rw [metric_blocks, Fin.sum_univ_three, Fin.sum_univ_three, column_p, column_v0,
    background_p,background_rho,← c_eq b i,hv,hB,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
  unfold gamma
  ring

theorem column_mass (i : Family) {b : ℝ} (hb : b ∈ fields) :
    metric (background b) (column i (background b)) (column i (background b)) =
      2*(1+w b i^2) := by
  obtain ⟨hv,hB⟩ := column_slots i hb
  have hm : (-(b*w b i)/c b i)^2 = w b i^2 - w b i := by
    rw [div_pow,neg_sq,mul_pow,div_eq_iff (pow_ne_zero 2 (c_ne i hb))]
    have h := w_relation i hb
    rw [show c b i^2 = 1+w b i by unfold w; ring]
    linear_combination -(w b i) * h
  rw [metric_column i hb,column_p,background_p,column_v0,← c_eq b i,hv,hB,
    ← sq (-(b*w b i)/c b i),hm]
  unfold w gamma
  ring

theorem pressure_dual (i : Family) {b : ℝ} (hb : b ∈ fields) (z : State) :
    magnetosonicRow i (background b) z =
      (z p + c b i*z (v 0) + (-(b*w b i)/c b i)*z (v 1) + w b i*z (mag 1)) /
        (2*(1+w b i^2)) := by
  rw [magnetosonicRow_apply,metric_column i hb z,column_mass i hb]

private theorem genuine_scalar {a d : ℝ} (hc : a ≠ 0)
    (hF : (a^2-1)*(a^2-d) = a^2) (hD : 2*a^2-(1+d+1) ≠ 0) :
    a + (((5:ℝ)/3-1)*1*(a^2-d) + a^2*(a^2-1)) /
      ((2*a^2-(1+d+1))*(2*a)) = a/2*(3-1/(3*(1+(a^2-1)^2))) := by
  have hp : 1+(a^2-1)^2 ≠ 0 := by positivity
  have hr : (a^2-d)/(2*a^2-(1+d+1)) = a^2/(1+(a^2-1)^2) := by
    apply (div_eq_div_iff hD hp).mpr
    linear_combination (a^2-2) * hF
  have hb : ((5:ℝ)/3-1)*1*(a^2-d)+a^2*(a^2-1) =
      a^2*(2*a^2-(1+d+1)) - (a^2-d)/3 := by
    linear_combination -hF
  rw [hb]
  calc
    _ = a + (a^2 - ((a^2-d)/(2*a^2-(1+d+1)))/3)/(2*a) := by
      field_simp <;> ring
    _ = _ := by
      rw [hr]
      field_simp <;> ring

theorem pressure_genuine (i : Family) {b : ℝ} (hb : b ∈ fields) :
    genuine i (background b) = c b i/2*(3-1/(3*(1+w b i^2))) := by
  have hd := dispersion_slope_ne i (background_oblique hb)
  rw [background_sound,background_alfven,background_tang,← sq_c i hb] at hd
  rw [genuine_eq i (background_oblique hb),background_sound,background_alfven,
    background_tang,← sq_c i hb,← c_eq b i,w,gamma]
  exact genuine_scalar (c_ne i hb) (dispersion i hb) hd

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.characteristic_gap
#print axioms MHDFourCusp.MHD.General.crossing_gap
#print axioms MHDFourCusp.MHD.General.alfven_gap
#print axioms MHDFourCusp.MHD.General.denominator_gap
#print axioms MHDFourCusp.MHD.General.signed_compression
#print axioms MHDFourCusp.MHD.General.pressure_column
#print axioms MHDFourCusp.MHD.General.pressure_dual
#print axioms MHDFourCusp.MHD.General.pressure_genuine

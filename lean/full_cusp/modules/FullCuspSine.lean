import FullCuspSchur
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The two angular derivatives in the sine chart

Write X for physical time, angle, label, and write W for physical
time, sine coordinates, label. The affine scaling of each angle
can be absorbed into the choice of transverse period. The entries
involving a transverse derivative are small even after two derivatives
of the inverse chart.
-/
namespace Cusp.FullSine
noncomputable section
open Set Filter FullCover FullLeaves FullLeaves.Well FullSchur
open scoped Topology ContDiff

abbrev X := ℝ × (Fin 2 → ℝ) × ℝ
abbrev W := Well.Space × ℝ

def et : X := (1,0,0)
def ea : X := (0,0,1)
def ey (i : Fin 2) : X := (0,Pi.single i 1,0)

structure Physical (f : X → ℝ) (x : X) (K ε μ : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f x
  time : fderiv ℝ f x et ≤ -μ
  angle : ∀ i, |fderiv ℝ f x (ey i)| ≤ ε
  tt : |hess f x et et| ≤ K
  ta : |hess f x et ea| ≤ K
  atime : |hess f x ea et| ≤ K
  ty : ∀ i, |hess f x et (ey i)| ≤ ε
  yt : ∀ i, |hess f x (ey i) et| ≤ ε
  ay : ∀ i, |hess f x ea (ey i)| ≤ ε
  ya : ∀ i, |hess f x (ey i) ea| ≤ ε
  yy : ∀ i j, |hess f x (ey i) (ey j)| ≤ ε

def coord (z : Z) (i : Fin 2) : ℝ := if i = 0 then z.1 else z.2

def sine (y r : Angles) (w : W) : X :=
  (w.1.1,(fun i => y i + r i * Real.arcsin (coord w.1.2 i)),w.2)

def da (x : ℝ) := (cap x)⁻¹
def dda (x : ℝ) := -capSlope x / (cap x)^2

def tangentMap (r : Angles) (w u : W) : X :=
  (u.1.1,(fun i => r i * (da (coord w.1.2 i) * coord u.1.2 i)),u.2)

def acceleration (r : Angles) (w u v : W) : X :=
  (0,(fun i => r i * (dda (coord w.1.2 i) * coord u.1.2 i * coord v.1.2 i)),0)

theorem inside_angle {z : Z} (hz : inWell z) (i : Fin 2) :
    |coord z i| < 99/100 := by
  unfold coord
  split
  · exact hz.1
  · exact hz.2

theorem open_angle {z : Z} (hz : inWell z) (i : Fin 2) :
    |coord z i| < 1 := (inside_angle hz i).trans (by norm_num)

theorem arcsin_jet {x : ℝ} (hx : |x| < 1) :
    HasDerivAt Real.arcsin (da x) x ∧ ContDiffAt ℝ 2 Real.arcsin x := by
  have pos : 0 < Real.cos (Real.arcsin x) := by
    rw [Real.cos_arcsin]
    exact cap_pos hx
  have inside : x ∈ Real.sinPartialHomeomorph.target := abs_lt.mp hx
  have der := Real.sinPartialHomeomorph.hasDerivAt_symm inside pos.ne'
    (Real.hasDerivAt_sin (Real.arcsin x))
  rw [Real.cos_arcsin] at der
  exact ⟨der,Real.sinPartialHomeomorph.contDiffAt_symm_deriv pos.ne' inside
    (Real.hasDerivAt_sin _) Real.contDiff_sin.contDiffAt⟩

theorem da_deriv {x : ℝ} (hx : |x| < 1) : HasDerivAt da (dda x) x :=
  (cap_deriv hx).inv (cap_pos hx).ne'

theorem angle_bound {x : ℝ} (hx : |x| < 99/100) :
    |da x| ≤ 8 ∧ |dda x| ≤ 512 := by
  have hi : |x| < 1 := hx.trans (by norm_num)
  have pos := cap_pos hi
  have low : 1/8 ≤ cap x := by
    nlinarith only [pos,cap_sq hi,sq_abs x,hx,abs_nonneg x]
  constructor
  · rw [da,abs_inv,abs_of_pos pos,inv_le_iff_one_le_mul₀ pos]
    linarith only [low]
  · rw [dda,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos pos),div_le_iff₀ (sq_pos_of_pos pos)]
    nlinarith only [cap_slope_bound hx,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) low 2]

variable {w : W} {y r : Angles}

theorem coord_smooth (i : Fin 2) : ContDiffAt ℝ 2 (fun p : W => coord p.1.2 i) w := by
  unfold coord
  by_cases hi : i = 0
  · simp only [if_pos hi]
    exact contDiffAt_fst.snd.fst
  · simp only [if_neg hi]
    exact contDiffAt_fst.snd.snd

theorem chart_smooth (hw : inWell w.1.2) (y r : Angles) : ContDiffAt ℝ 2 (sine y r) w := by
  apply contDiffAt_fst.fst.prodMk
  apply ContDiffAt.prodMk _ contDiffAt_snd
  refine contDiffAt_pi.mpr fun i => ?_
  have a := (arcsin_jet (open_angle hw i)).2.comp w
    (f := fun q : W => coord q.1.2 i) (coord_smooth i)
  exact (contDiffAt_const (c := y i)).add
    ((contDiffAt_const (c := r i)).mul a)

def line (w u : W) (t : ℝ) := w + t • u

@[simp] theorem line_zero (w u : W) : line w u 0 = w := by simp [line]

theorem line_deriv (w u : W) : HasDerivAt (line w u) u 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add w

theorem coord_line (w u : W) (i : Fin 2) :
    HasDerivAt (fun t => coord (line w u t).1.2 i) (coord u.1.2 i) 0 := by
  have d (x v : ℝ) : HasDerivAt (fun t => x + t*v) v 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x
  unfold coord
  by_cases hi : i = 0
  · simp only [if_pos hi]
    exact d _ _
  · simp only [if_neg hi]
    exact d _ _

theorem chart_line (hw : inWell w.1.2) (y r : Angles) (u : W) :
    HasDerivAt (sine y r ∘ line w u) (tangentMap r w u) 0 := by
  have d (x v : ℝ) : HasDerivAt (fun t => x + t*v) v 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x
  have angles : HasDerivAt (fun t i => y i + r i * Real.arcsin (coord (line w u t).1.2 i))
      (fun i => r i * (da (coord w.1.2 i) * coord u.1.2 i)) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    have a : HasDerivAt Real.arcsin (da (coord w.1.2 i)) (coord (line w u 0).1.2 i) := by
      rw [line_zero]
      exact (arcsin_jet (open_angle hw i)).1
    exact ((a.comp (h := fun t => coord (line w u t).1.2 i) 0 (coord_line w u i)).const_mul (r i)).const_add (y i)
  exact (d w.1.1 u.1.1).prodMk (angles.prodMk (d w.2 u.2))

theorem tangent_line (hw : inWell w.1.2) (r : Angles) (u v : W) :
    HasDerivAt (fun t => tangentMap r (line w u t) v) (acceleration r w u v) 0 := by
  have d : HasDerivAt (fun t i => r i * (da (coord (line w u t).1.2 i) * coord v.1.2 i))
      (fun i => r i * (dda (coord w.1.2 i) * coord u.1.2 i * coord v.1.2 i)) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    have a : HasDerivAt da (dda (coord w.1.2 i)) (coord (line w u 0).1.2 i) := by
      rw [line_zero]
      exact da_deriv (open_angle hw i)
    exact ((a.comp (h := fun t => coord (line w u t).1.2 i) 0 (coord_line w u i)).mul_const (coord v.1.2 i)).const_mul (r i)
  exact (hasDerivAt_const _ _).prodMk (d.prodMk (hasDerivAt_const _ _))

theorem chart_first (hw : inWell w.1.2) (y r : Angles) (u : W) :
    fderiv ℝ (sine y r) w u = tangentMap r w u := by
  have h : DifferentiableAt ℝ (sine y r) (line w u 0) := by
    rw [line_zero]
    exact (chart_smooth hw y r).differentiableAt (by norm_num)
  simpa only [line_zero] using
    (h.hasFDerivAt.comp_hasDerivAt _ (line_deriv w u)).unique (chart_line hw y r u)

theorem first {f : X → ℝ} (hw : inWell w.1.2) (h : ContDiffAt ℝ 2 f (sine y r w)) (u : W) :
    fderiv ℝ (f ∘ sine y r) w u = fderiv ℝ f (sine y r w) (tangentMap r w u) := by
  rw [fderiv_comp w (h.differentiableAt (by norm_num))
    ((chart_smooth hw y r).differentiableAt (by norm_num)),ContinuousLinearMap.comp_apply,
    chart_first hw]

theorem second {f : X → ℝ} (hw : inWell w.1.2) (h : ContDiffAt ℝ 2 f (sine y r w))
    (u v : W) :
    hess (f ∘ sine y r) w u v =
      hess f (sine y r w) (tangentMap r w u) (tangentMap r w v) +
      fderiv ℝ f (sine y r w) (acceleration r w u v) := by
  have d : DifferentiableAt ℝ (fderiv ℝ f) ((sine y r ∘ line w u) 0) := by
    rw [Function.comp_apply,line_zero]
    exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have k := d.hasFDerivAt.comp_hasDerivAt _ (chart_line hw y r u)
  have rhs := k.clm_apply (tangent_line hw r u v)
  have f' : DifferentiableAt ℝ (fderiv ℝ (f ∘ sine y r)) (line w u 0) := by
    rw [line_zero]
    exact ((h.comp w (chart_smooth hw y r)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt le_rfl
  have lhs := (f'.hasFDerivAt.comp_hasDerivAt _ (line_deriv w u)).clm_apply
    (hasDerivAt_const 0 v)
  have same : ∀ᶠ t in 𝓝 (0:ℝ), fderiv ℝ (f ∘ sine y r) (line w u t) v =
      fderiv ℝ f (sine y r (line w u t)) (tangentMap r (line w u t) v) := by
    have continuous : Tendsto (line w u) (𝓝 0) (𝓝 w) := by
      simpa only [line_zero] using (line_deriv w u).continuousAt.tendsto
    have inner : ∀ᶠ p : W in 𝓝 w, inWell p.1.2 := by
      have h₁ : Continuous (fun p : W => |p.1.2.1|) := continuous_fst.snd.fst.abs
      have h₂ : Continuous (fun p : W => |p.1.2.2|) := continuous_fst.snd.snd.abs
      exact ((h₁.tendsto w).eventually (gt_mem_nhds hw.1)).and
        ((h₂.tendsto w).eventually (gt_mem_nhds hw.2))
    filter_upwards [continuous.eventually inner,
      ((chart_smooth hw y r).continuousAt.tendsto.comp continuous).eventually
        (h.eventually (by simp))] with t t₁ t₂
    exact first t₁ t₂ v
  have res := lhs.unique (rhs.congr_of_eventuallyEq same)
  simpa only [line_zero,Function.comp_apply,map_zero,add_zero,hess] using res

/-! Component estimates. The constants are uniform on the fixed sine
rectangle. The bound R accounts for the two period scales. -/

def transverse (d : Z) : W := ((0,d),0)

def sizeZ (d : Z) := |d.1|+|d.2|

def angle (v : Angles) : X := (0,v,0)

def sizeA (v : Angles) := |v 0|+|v 1|

def speed (r : Angles) (w : W) (d : Z) : Angles :=
  fun i => r i * (da (coord w.1.2 i) * coord d i)

def bend (r : Angles) (w : W) (d : Z) : Angles :=
  fun i => r i * (dda (coord w.1.2 i) * coord d i * coord d i)

theorem sizeA_nonneg (v : Angles) : 0 ≤ sizeA v := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem angle_bound_linear {L : X →L[ℝ] ℝ} {ε : ℝ}
    (bound : ∀ i, |L (ey i)| ≤ ε) (v : Angles) :
    |L (angle v)| ≤ ε*sizeA v := by
  have split : angle v = v 0 • ey 0 + v 1 • ey 1 := by
    unfold angle ey
    apply Prod.ext
    · simp
    apply Prod.ext
    · funext i
      revert i
      rw [Fin.forall_fin_two]
      simp [Pi.single_apply]
    simp
  rw [split,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (bound 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (bound 1) (abs_nonneg _))).trans_eq (by unfold sizeA; ring)

theorem angle_bound_bilinear {B : X →L[ℝ] X →L[ℝ] ℝ} {ε : ℝ}
    (bound : ∀ i j, |B (ey i) (ey j)| ≤ ε) (v : Angles) :
    |B (angle v) (angle v)| ≤ ε*sizeA v*sizeA v := by
  apply angle_bound_linear
  exact fun j => angle_bound_linear (L := B.flip (ey j)) (fun i => bound i j) v

variable {R : ℝ}

theorem speed_bound (hr : ∀ i, |r i| ≤ R) (hw : inWell w.1.2) (d : Z) :
    sizeA (speed r w d) ≤ 8*R*sizeZ d := by
  have hR := (abs_nonneg _).trans (hr 0)
  have comp (i : Fin 2) : |speed r w d i| ≤ R * (8 * |coord d i|) := by
    unfold speed
    rw [abs_mul,abs_mul]
    exact mul_le_mul (hr i) (mul_le_mul_of_nonneg_right
      (angle_bound (inside_angle hw i)).1 (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hR
  exact (add_le_add (comp 0) (comp 1)).trans_eq (by simp [sizeZ,coord]; ring)

theorem bend_bound (hr : ∀ i, |r i| ≤ R) (hw : inWell w.1.2) (d : Z) :
    sizeA (bend r w d) ≤ 512*R*(sizeZ d)^2 := by
  have hR := (abs_nonneg _).trans (hr 0)
  have comp (i : Fin 2) : |bend r w d i| ≤ R * (512 * |coord d i| * |coord d i|) := by
    unfold bend
    rw [abs_mul,abs_mul,abs_mul]
    apply mul_le_mul (hr i) _ (by positivity) hR
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (angle_bound (inside_angle hw i)).2 (abs_nonneg _)) (abs_nonneg _)
  apply (add_le_add (comp 0) (comp 1)).trans
  simp [coord,sizeZ]
  linarith only [mul_nonneg hR (mul_nonneg (abs_nonneg d.1) (abs_nonneg d.2))]

@[simp] theorem tangent_time : tangentMap r w (axis,0) = et := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    simp [tangentMap,axis,et,coord]
  · rfl

@[simp] theorem tangent_label : tangentMap r w (vertical Space) = ea := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    simp [tangentMap,vertical,ea,coord]
  · rfl

@[simp] theorem acceleration_time_left (v : W) : acceleration r w (axis,0) v = 0 := by
  simp [acceleration,axis,coord]
  rfl

@[simp] theorem acceleration_time_right (u : W) : acceleration r w u (axis,0) = 0 := by
  simp [acceleration,axis,coord]
  rfl

@[simp] theorem acceleration_label_left (v : W) : acceleration r w (vertical Space) v = 0 := by
  simp [acceleration,vertical,coord]
  rfl

@[simp] theorem acceleration_label_right (u : W) : acceleration r w u (vertical Space) = 0 := by
  simp [acceleration,vertical,coord]
  rfl

theorem small_angle {f : X → ℝ} {x : X} {K ε μ : ℝ} (h : Physical f x K ε μ) : 0 ≤ ε :=
  (abs_nonneg _).trans (h.angle 0)

def cost (R : ℝ) := 64*R^2 + 520*R

theorem price (hR : 0 ≤ R) : 8*R ≤ cost R := by
  unfold cost
  linarith only [hR,sq_nonneg R]

theorem first_angle_bound {L : X →L[ℝ] ℝ} {ε : ℝ} (hr : ∀ i, |r i| ≤ R)
    (hw : inWell w.1.2) (bound : ∀ i, |L (ey i)| ≤ ε) (d : Z) :
    |L (tangentMap r w ((0,d),0))| ≤ (cost R * ε)*(|d.1|+|d.2|) := by
  have hε := (abs_nonneg _).trans (bound 0)
  have hR := (abs_nonneg _).trans (hr 0)
  apply (angle_bound_linear bound (speed r w d)).trans
  apply (mul_le_mul_of_nonneg_left (speed_bound hr hw d) hε).trans
  unfold sizeZ
  nlinarith only [mul_le_mul_of_nonneg_right (price hR)
    (mul_nonneg hε (add_nonneg (abs_nonneg d.1) (abs_nonneg d.2)))]

theorem second_angle_bound {B : X →L[ℝ] X →L[ℝ] ℝ} {L : X →L[ℝ] ℝ}
    {ε : ℝ} (hr : ∀ i, |r i| ≤ R)
    (hw : inWell w.1.2) (one : ∀ i, |L (ey i)| ≤ ε)
    (two : ∀ i j, |B (ey i) (ey j)| ≤ ε) (d : Z) :
    |B (tangentMap r w ((0,d),0)) (tangentMap r w ((0,d),0)) +
      L (acceleration r w ((0,d),0) ((0,d),0))| ≤
       (cost R * ε)*(|d.1|+|d.2|)^2 := by
  have hε := (abs_nonneg _).trans (one 0)
  have hR := (abs_nonneg _).trans (hr 0)
  have h₁ := mul_le_mul_of_nonneg_left (bend_bound hr hw d) hε
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sizeA_nonneg _) (speed_bound hr hw d) 2) hε
  apply (abs_add_le _ _).trans
  apply (add_le_add (angle_bound_bilinear two (speed r w d))
    (angle_bound_linear one (bend r w d))).trans
  unfold sizeZ at h₁ h₂
  unfold cost
  linarith only [h₁,h₂,mul_nonneg (mul_nonneg hε hR) (sq_nonneg (|d.1|+|d.2|))]

variable {f : X → ℝ} {K ε μ : ℝ}

theorem Physical.raw (h : Physical f (sine y r w) K ε μ) (hr : ∀ i, |r i| ≤ R)
    (hw : inWell w.1.2) : RawBlocks (hess (f ∘ sine y r) w) K (cost R*ε) := by
  have eq := second hw h.smooth
  constructor
  · rw [eq]
    simpa only [tangent_time,acceleration_time_left,map_zero,add_zero] using h.tt
  · rw [eq]
    simpa only [tangent_time,tangent_label,acceleration_time_left,map_zero,add_zero] using h.ta
  · rw [eq]
    simpa only [tangent_time,tangent_label,acceleration_label_left,map_zero,add_zero] using h.atime
  · intro d
    rw [eq,tangent_time,acceleration_time_left,map_zero,add_zero]
    exact first_angle_bound hr hw h.ty d
  · intro d
    rw [eq,tangent_time,acceleration_time_right,map_zero,add_zero]
    exact first_angle_bound (L := (hess f (sine y r w)).flip et) hr hw h.yt d
  · intro d
    rw [eq,tangent_label,acceleration_label_left,map_zero,add_zero]
    exact first_angle_bound hr hw h.ay d
  · intro d
    rw [eq,tangent_label,acceleration_label_right,map_zero,add_zero]
    exact first_angle_bound (L := (hess f (sine y r w)).flip ea) hr hw h.ya d
  · intro d
    rw [eq]
    exact second_angle_bound hr hw h.angle h.yy d

theorem Physical.compression (h : Physical f (sine y r w) K ε μ) (hw : inWell w.1.2) :
    fderiv ℝ (f ∘ sine y r) w (axis,0) ≤ -μ := by
  rw [first hw h.smooth,tangent_time]
  exact h.time

end
end Cusp.FullSine
#print axioms Cusp.FullSine.Physical.raw

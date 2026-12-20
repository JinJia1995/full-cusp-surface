import FullCuspClock
import FullCuspModel
import FriedrichsSmoothJetCommute
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Regularity and smallness of the additional initial data

Uniformity in the center follows by writing all shifted trigonometric
functions in the same finite-dimensional space.
-/
namespace Cusp.FullClock
open Cartesian Set Strip StripNorm FullCurrent MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology Real
noncomputable section

variable {χ : ℝ → ℝ} {d : Plane → ℝ}

theorem data_smooth (hc : ContDiff ℝ ∞ χ) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (data χ d) := by
  apply vec.contDiff.comp
  apply contDiff_pi.mpr
  rintro (_|⟨j,i⟩)
  · exact (hc.comp (longitudinal 2).contDiff).mul (hd.comp transverse.contDiff)
  · exact ((hc.comp (longitudinal 2).contDiff).mul (longitudinal 2).contDiff).mul
      (((hd.fderiv_right (by simp)).comp transverse.contDiff).clm_apply contDiff_const)

def per : Fin 2 → ℝ := fun _ => 2*π

theorem per_pos (i : Fin 2) : 0 < per i := mul_pos zero_lt_two Real.pi_pos

def axes3 (i : Fin 3) : Point 2 := Pi.single i 1

def jets (χ : ℝ → ℝ) (d : Plane → ℝ) (α : List (Fin 3)) :=
  Chain.mixed axes3 α (data χ d ∘ spatial 2)

theorem data_periodic (hd : ContDiff ℝ ∞ d) (i : Fin 2)
    (h : Function.Periodic d (per i • (Pi.single i 1 : Plane))) (x : Space 2) :
    data χ d (x + per i • e (some i.succ)) = data χ d x := by
  let z := per i • (Pi.single i 1 : Plane)
  have he : fderiv ℝ d (transverse x + z) = fderiv ℝ d (transverse x) := by
    have hj : (fun y => d (y+z)) = d := funext h
    have hh := ((hd.differentiable (by simp) (transverse x+z)).hasFDerivAt.comp
      (transverse x) ((hasFDerivAt_id (𝕜 := ℝ) (transverse x)).add_const z))
    change HasFDerivAt (fun y => d (y+z)) _ (transverse x) at hh
    rw [hj] at hh
    exact hh.fderiv.symm
  have hx : longitudinal 2 (e (some i.succ)) = 0 := by
    simp [longitudinal,e,Pi.single_apply]
  unfold data
  simp only [map_add,map_smul,hx,smul_zero,add_zero,transverse_ey]
  rw [h (transverse x),he]

theorem weak {R : ℝ} (hc : ContDiff ℝ ∞ χ) (out : ∀ x : ℝ, R ≤ |x| → χ x = 0)
    (hd : ContDiff ℝ ∞ d) (hp : ∀ i : Fin 2, Function.Periodic d (per i • (Pi.single i 1 : Plane)))
    (N : ℕ) : WeakPerturbation N per 0 R (jets χ d) := by
  have smooth (α : List (Fin 3)) : ContDiff ℝ ∞ (jets χ d α) :=
    Embedding.mixed_smooth axes3 α ((data_smooth hc hd).comp (spatial 2).contDiff)
  constructor
  · intro α _ K hK
    exact continuous_square hK (smooth α).continuous
  · intro α _ i
    unfold jets
    rw [Embedding.mixed_append]
    exact LocalConstruction.smooth_weakPartial _ (smooth α) (axes3 i)
  · intro i
    apply Eventually.of_forall
    intro x
    change data χ d (spatial 2 (x + _)) = data χ d (spatial 2 x)
    rw [map_add,map_smul,spatial_single]
    exact data_periodic hd i (hp i) _
  · apply Eventually.of_forall
    intro x hx
    rw [sub_zero] at hx
    have hz : χ (longitudinal 2 (spatial 2 x)) = 0 := out _ hx
    change data χ d (spatial 2 x) = 0
    apply PiLp.ext
    rintro (_|⟨j,i⟩)
    · change χ (longitudinal 2 (spatial 2 x)) * _ = (0:ℝ)
      rw [hz,zero_mul]
    · change χ (longitudinal 2 (spatial 2 x)) * _ * _ = (0:ℝ)
      rw [hz,zero_mul,zero_mul]

abbrev Param := ℝ × Plane × Plane

def modes (a : Param) (y : Plane) : ℝ :=
  a.1 + a.2.1 0 * Real.cos (y 0) + a.2.1 1 * Real.cos (y 1) +
    a.2.2 0 * Real.sin (y 0) + a.2.2 1 * Real.sin (y 1)

theorem modes_smooth : ContDiff ℝ ∞ (fun x : Param × Plane => modes x.1 x.2) := by
  unfold modes
  have cy (i : Fin 2) : ContDiff ℝ ∞ (fun x : Param × Plane => Real.cos (x.2 i)) :=
    ContDiff.cos (by fun_prop)
  have sy (i : Fin 2) : ContDiff ℝ ∞ (fun x : Param × Plane => Real.sin (x.2 i)) :=
    ContDiff.sin (by fun_prop)
  exact ((((contDiff_fst.comp contDiff_fst).add ((by fun_prop : ContDiff ℝ ∞
    (fun x : Param × Plane => x.1.2.1 0)).mul (cy 0))).add ((by fun_prop : ContDiff ℝ ∞
    (fun x : Param × Plane => x.1.2.1 1)).mul (cy 1))).add ((by fun_prop : ContDiff ℝ ∞
    (fun x : Param × Plane => x.1.2.2 0)).mul (sy 0))).add ((by fun_prop : ContDiff ℝ ∞
    (fun x : Param × Plane => x.1.2.2 1)).mul (sy 1))

theorem modes_contDiff (a : Param) : ContDiff ℝ ∞ (modes a) :=
  modes_smooth.comp (contDiff_const.prodMk contDiff_id)

theorem modes_periodic (a : Param) (i : Fin 2) :
    Function.Periodic (modes a) (per i • (Pi.single i 1 : Plane)) := by
  intro x
  fin_cases i <;>
    simp [per,modes,Pi.single_apply,Real.cos_add_two_pi,Real.sin_add_two_pi]

def coeff (κ : ℝ) (p : FullCover.Slope) (z : Plane) : Param :=
  (-2*κ, fun i => κ * Real.cos (z i) - p i * Real.sin (z i),
    fun i => κ * Real.sin (z i) + p i * Real.cos (z i))

theorem coeff_eq (κ : ℝ) (p : FullCover.Slope) (z y : Plane) :
    1 + modes (coeff κ p z) y = FullCover.rate (FullCover.qCos κ) FullCover.vSin p (y-z) := by
  rw [FullCover.rate,FullCover.dot]
  simp only [modes,coeff,FullCover.qCos,FullCover.vSin_apply,Pi.sub_apply,
    Real.cos_sub,Real.sin_sub]
  ring

theorem coeff_norm {κ : ℝ} {p : FullCover.Slope} (hp : ‖p‖ ≤ κ) (z : Plane) :
    ‖coeff κ p z‖ ≤ 2*κ := by
  have hk : 0 ≤ κ := (norm_nonneg _).trans hp
  have h (i : Fin 2) : ‖p i‖ ≤ κ := (PiLp.norm_apply_le _ _).trans hp
  have hm (c : ℝ) (hc : |c| ≤ 1) {x : ℝ} (hx : ‖x‖ ≤ κ) : ‖x*c‖ ≤ κ := by
    rw [norm_mul]
    exact (mul_le_mul hx (show ‖c‖ ≤ 1 from hc) (norm_nonneg _) hk).trans (by simp)
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_)
  · change ‖-2*κ‖ ≤ 2*κ
    simp [norm_mul,Real.norm_eq_abs,abs_of_nonneg hk]
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*κ)).mpr
    intro i
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (hm _ (Real.abs_cos_le_one _) (by simp [abs_of_nonneg hk] : ‖κ‖ ≤ κ))
      (hm _ (Real.abs_sin_le_one _) (h i))
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*κ)).mpr
    intro i
    refine (norm_add_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (hm _ (Real.abs_sin_le_one _) (by simp [abs_of_nonneg hk] : ‖κ‖ ≤ κ))
      (hm _ (Real.abs_cos_le_one _) (h i))


theorem data_joint (hc : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun v : Param × Space 2 => data χ (modes v.1) v.2) := by
  have hL := (longitudinal 2).contDiff (n := ∞) |>.comp (contDiff_snd (E := Param))
  have hY : ContDiff ℝ ∞ (fun v : Param × Space 2 => transverse v.2) :=
    transverse.contDiff.comp contDiff_snd
  have hf : ContDiff ℝ ∞ (Function.uncurry (fun v : Param × Space 2 => modes v.1)) :=
    modes_smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  apply vec.contDiff.comp
  apply contDiff_pi.mpr
  rintro (_|⟨j,i⟩)
  · exact (hc.comp hL).mul (modes_smooth.comp (contDiff_fst.prodMk hY))
  · exact ((hc.comp hL).mul hL).mul (hf.fderiv_apply hY contDiff_const (by simp))

theorem jets_joint (hc : ContDiff ℝ ∞ χ) (α : List (Fin 3)) :
    ContDiff ℝ ∞ (Function.uncurry (fun a => jets χ (modes a) α)) := by
  induction α using List.reverseRecOn with
  | nil =>
    exact (data_joint hc).comp (contDiff_fst.prodMk ((spatial 2).contDiff.comp contDiff_snd))
  | append_singleton α i ih =>
    have j : ContDiff ℝ ∞ (Function.uncurry
        (fun w : Param × Point 2 => jets χ (modes w.1) α)) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have h := j.fderiv_apply (contDiff_snd (n := ∞))
      (contDiff_const (c := axes3 i)) (by simp)
    simp only [Function.uncurry,jets,Embedding.mixed_append]
    exact h

theorem jets_zero (χ : ℝ → ℝ) (α : List (Fin 3)) :
    jets χ (modes 0) α = 0 := by
  induction α using List.reverseRecOn with
  | nil =>
    have hz : modes 0 = (fun _ => 0) := by funext x; simp [modes]
    rw [hz]
    funext x
    change data χ (fun _ => 0) _ = 0
    apply PiLp.ext
    rintro (_|⟨j,i⟩)
    · change _ * (0:ℝ) = 0
      exact mul_zero _
    · change _ * fderiv ℝ (fun _ : Plane => (0:ℝ)) _ _ = (0:ℝ)
      simp
  | append_singleton α i ih =>
    funext x
    unfold jets
    rw [Embedding.mixed_append]
    change fderiv ℝ (jets χ (modes 0) α) x _ = (0:W)
    rw [ih]
    simp

theorem norm_continuous (hc : ContDiff ℝ ∞ χ) (N : ℕ) (R : ℝ) :
    Continuous (fun a => FullShear.Aug.size N per 0 R (jets χ (modes a))) := by
  apply Real.continuous_sqrt.comp
  unfold FullShear.Aug.mass
  apply continuous_finset_sum
  intro α _
  exact continuous_parametric_integral_of_continuous
    (f := fun a x => ‖jets χ (modes a) α x‖^2) ((jets_joint hc α).continuous.norm.pow 2)
    (show IsCompact (supportCell per 0 R) from isCompact_Icc)

theorem small_jets (hc : ContDiff ℝ ∞ χ) (N : ℕ) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ κ : ℝ, κ ≤ δ → ∀ p : FullCover.Slope, ‖p‖ ≤ κ → ∀ z : Plane,
    FullShear.Aug.size N per 0 R (jets χ (modes (coeff κ p z))) < η := by
  have hz : FullShear.Aug.size N per 0 R (jets χ (modes 0)) < η := by
    simpa [FullShear.Aug.size,FullShear.Aug.mass,jets_zero] using hη
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp
    ((norm_continuous hc N R).continuousAt.eventually (gt_mem_nhds hz))
  refine ⟨r/3,by positivity,fun κ hκ p hp z => H ?_⟩
  rw [dist_zero_right]
  linarith [coeff_norm hp z]

theorem modes_bounds {κ : ℝ} {p : FullCover.Slope} (hp : ‖p‖ ≤ κ) (z y : Plane) :
    |modes (coeff κ p z) y| ≤ 10*κ ∧
      ∀ i : Fin 2, |fderiv ℝ (modes (coeff κ p z)) y (Pi.single i 1)| ≤ 4*κ := by
  let a := coeff κ p z
  have ha := coeff_norm hp z
  change ‖a‖ ≤ _ at ha
  rw [Prod.norm_def,Prod.norm_def] at ha
  obtain ⟨ha₁,ha₂⟩ := max_le_iff.mp ha
  obtain ⟨hb,hc⟩ := max_le_iff.mp ha₂
  have h (x z : ℝ) (hx : ‖x‖ ≤ 2*κ) (hz : |z| ≤ 1) : |x*z| ≤ 2*κ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg x) hz).trans hx
  have t (i : Fin 2) := (norm_le_pi_norm a.2.1 i).trans hb
  have u (i : Fin 2) := (norm_le_pi_norm a.2.2 i).trans hc
  constructor
  · change |modes a y| ≤ _
    rw [modes]
    have ha₁' : |a.1| ≤ 2*κ := ha₁
    calc
      _ ≤ (((|a.1| + |a.2.1 0 * Real.cos (y 0)|) + |a.2.1 1 * Real.cos (y 1)|)
          + |a.2.2 0 * Real.sin (y 0)|) + |a.2.2 1 * Real.sin (y 1)| := by
            repeat' first | apply (abs_add_le _ _).trans | apply add_le_add | exact le_rfl
      _ ≤ _ := by
          linarith [h _ _ (t 0) (Real.abs_cos_le_one (y 0)),
            h _ _ (t 1) (Real.abs_cos_le_one (y 1)),h _ _ (u 0) (Real.abs_sin_le_one (y 0)),
            h _ _ (u 1) (Real.abs_sin_le_one (y 1))]
  · intro i
    let ev (j : Fin 2) : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have e (j : Fin 2) : HasFDerivAt (fun x : Plane => x j) (ev j) y := (ev j).hasFDerivAt
    have m := ((((hasFDerivAt_const a.1 y (𝕜 := ℝ)).add ((e 0).cos.const_mul (a.2.1 0))).add
      ((e 1).cos.const_mul (a.2.1 1))).add ((e 0).sin.const_mul (a.2.2 0))).add
      ((e 1).sin.const_mul (a.2.2 1))
    change |fderiv ℝ (modes a) y _| ≤ _
    unfold modes
    rw [m.fderiv]
    have l (j : Fin 2) : |a.2.1 j * -Real.sin (y j) + a.2.2 j * Real.cos (y j)| ≤ 4*κ := by
      refine (abs_add_le _ _).trans ?_
      linarith [h _ _ (t j) (show |-Real.sin (y j)| ≤ 1 by simpa using Real.abs_sin_le_one (y j)),
        h _ _ (u j) (Real.abs_cos_le_one (y j))]
    fin_cases i <;> simp [ev,Pi.single_apply] <;> first | simpa using l 0 | simpa using l 1

end
end Cusp.FullClock

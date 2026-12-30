import MHDFourCusp.TiltedNativePointwise
import MHDFourCusp.TiltedDriftEstimate

/-! Uniform pressure and pressure-slope drift for the actual augmented
MHD restart. The constants depend on the common compact state range
and spatial budget, not on the particular graph or restart cut. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.Chain FullShear Set Filter
open Divergence (Point dt dx)
open TiltedDriftEstimate (dirDeriv)
open scoped ContDiff Topology

private def mat : Fin 3 → Aux → Aux →L[ℝ] Aux := Fin.cases op trans
private abbrev ax (i : Fin 3) : Space := Pi.single i 1
private abbrev sp := Cartesian.spatial 2

private theorem mat_smooth {w : Aux} (hw : w ∈ domain) (i : Fin 3) :
    ContDiffAt ℝ ∞ (mat i) w := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact symmetric.longitudinal w hw
  · exact symmetric.transverse j w hw

private theorem mat_uniform {K : Set Aux} (hK : IsCompact K) (hsub : K ⊆ domain) :
    ∃ M ≥ (0:ℝ), ∀ w ∈ K, ∀ i,
      ‖mat i w‖ ≤ M ∧ ‖fderiv ℝ (mat i) w‖ ≤ M := by
  let g (w : Aux) := ∑ i : Fin 3, (‖mat i w‖ + ‖fderiv ℝ (mat i) w‖)
  have hc : ContinuousOn g K := by
    apply continuousOn_finset_sum
    intro i _
    intro w hw
    have h := mat_smooth (hsub hw) i
    exact (h.continuousAt.norm.add
      (h.fderiv_right (m := ∞) (by simp)).continuousAt.norm).continuousWithinAt
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn hc).bddAbove
  refine ⟨max 0 M,le_max_left _ _,fun w hw i => ?_⟩
  have hsum : ‖mat i w‖ + ‖fderiv ℝ (mat i) w‖ ≤ max 0 M :=
    (Finset.single_le_sum (f := fun j => ‖mat j w‖ + ‖fderiv ℝ (mat j) w‖)
      (fun j _ => add_nonneg (norm_nonneg (mat j w)) (norm_nonneg (fderiv ℝ (mat j) w))) (Finset.mem_univ i)).trans
      ((hM ⟨w,hw,rfl⟩).trans (le_max_right _ _))
  exact ⟨(le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (mat i) w))).trans hsum,
    (le_add_of_nonneg_left (norm_nonneg (mat i w))).trans hsum⟩

private theorem col {F : Extended} (h : ContDiff ℝ ∞ F) (s : ℝ) (x : Space) (j : Fin 3) :
    dirDeriv F (dx j) (event s x) =
      Chain.directional ax j (fun y => F (event s y) - (Aug.pair rest 0 : Aux)) x := by
  have hs : HasFDerivAt (fun y => event s y) sp x :=
    sp.hasFDerivAt.const_add (s • dt)
  have hd := ((h.differentiable (by simp) _).hasFDerivAt.comp x hs).sub_const (Aug.pair rest 0)
  change HasFDerivAt (fun y => F (event s y) - (Aug.pair rest 0 : Aux)) _ x at hd
  change fderiv ℝ F (event s x) (dx j) = fderiv ℝ _ x (ax j)
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,Cartesian.spatial_single]
  rfl

private theorem col2 {F : Extended} (h : ContDiff ℝ ∞ F) (s : ℝ) (x : Space)
    (i j : Fin 3) :
    dirDeriv (dirDeriv F (dx i)) (dx j) (event s x) =
      mixed ax [i,j] (fun y => F (event s y) - (Aug.pair rest 0 : Aux)) x := by
  have hs : HasFDerivAt (fun y => event s y) sp x :=
    sp.hasFDerivAt.const_add (s • dt)
  have hh : ContDiff ℝ ∞ (dirDeriv F (dx i)) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  have hd := (hh.differentiable (by simp) _).hasFDerivAt.comp x hs
  change HasFDerivAt (fun y => dirDeriv F (dx i) (event s y)) _ x at hd
  change _ = fderiv ℝ (Chain.directional ax i (fun y => F (event s y) - (Aug.pair rest 0 : Aux))) x (ax j)
  rw [show Chain.directional ax i (fun y => F (event s y) - (Aug.pair rest 0 : Aux)) =
      fun y => dirDeriv F (dx i) (event s y) from funext (fun y => (col h s y i).symm),
    hd.fderiv,ContinuousLinearMap.comp_apply,Cartesian.spatial_single]
  rfl

private theorem clock_line (s : ℝ) (x : Space) :
    HasDerivAt (fun t => event t x) dt s := by
  simpa only [one_smul] using
    ((hasDerivAt_id' s).smul_const dt).add_const (sp x)

private theorem space_line (s x : ℝ) (y : Space) :
    HasDerivAt (fun u => event s (y+u • ax 0)) (dx 0) x := by
  have he (u : ℝ) : event s (y+u • ax 0) = event s y + u • dx 0 := by
    rw [event,event,map_add,map_smul,Cartesian.spatial_single,add_assoc]
    rfl
  simp_rw [he]
  simpa only [one_smul] using ((hasDerivAt_id' x).smul_const (dx 0)).const_add (event s y)

theorem uniform_pressure_drifts {K : Set Aux} (hK : IsCompact K) (hsub : K ⊆ domain)
    (E : ℝ) (hE : 0 ≤ E) (L : Aux →L[ℝ] ℝ) :
    ∃ M₀ ≥ (0:ℝ), ∃ M₁ ≥ (0:ℝ),
      ∀ (r : ℝ) (R : Space → ℝ) (g : Datum) (F : Extended), Step K r E R g F →
      ∀ s ∈ Ioo (-r) r, ∀ (y : Space) (x : ℝ),
      let P : ℝ → ℝ → ℝ := fun t u => L (F (event t (y+u • ax 0)))
      DifferentiableAt ℝ (P s) x ∧
      (DifferentiableAt ℝ (fun t => P t x) s ∧
        |deriv (fun t => P t x) s| ≤ M₀) ∧
      (DifferentiableAt ℝ (fun t => deriv (P t) x) s ∧
        |deriv (fun t => deriv (P t) x) s| ≤ M₁) := by
  obtain ⟨M,hM,hmat⟩ := mat_uniform hK hsub
  obtain ⟨C,hC,bound⟩ := uniform_step_spatial_three
  let b := C * Real.sqrt E
  have hb : 0 ≤ b := mul_nonneg hC (Real.sqrt_nonneg _)
  refine ⟨‖L‖*(3*(M*b)),by positivity,‖L‖*(3*(M*b+M*b*b)),by positivity,?_⟩
  intro r R g F a s hs y x
  let z := event s (y+x • ax 0)
  have hz : |clock z| < r := by change |clock (event s _)| < r; rw [clock_event]; exact abs_lt.mpr hs
  have hval := hsub (step_values a hz.le)
  have hcoeff := hmat (F z) (step_values a hz.le)
  have he : dirDeriv F dt =ᶠ[𝓝 z] fun p => -(∑ i, mat i (F p) (dirDeriv F (dx i) p)) := by
    have hop : IsOpen {p : Point | |clock p| < r} :=
      isOpen_lt (continuous_apply (none : Option (Fin 3))).abs continuous_const
    filter_upwards [hop.mem_nhds hz] with p hp
    have hh := step_equation a hp
    unfold Cartesian.equation at hh
    rw [Fin.sum_univ_succ]
    change fderiv ℝ F p dt = -(op (F p) (fderiv ℝ F p (dx 0)) +
      ∑ i : Fin 2, trans i (F p) (fderiv ℝ F p (dx i.succ)))
    exact eq_neg_of_add_eq_zero_left (by simpa only [← add_assoc] using hh)
  have h₁ (i : Fin 3) : ‖dirDeriv F (dx i) z‖ ≤ b := by
    rw [show z = event s (y+x • ax 0) from rfl,col a.smooth]
    exact bound K r E R g F hE a s ⟨hs.1.le,hs.2.le⟩ _ [i] (by simp)
  have h₂ (i : Fin 3) : ‖dirDeriv (dirDeriv F (dx i)) (dx 0) z‖ ≤ b := by
    rw [show z = event s (y+x • ax 0) from rfl,col2 a.smooth]
    exact bound K r E R g F hE a s ⟨hs.1.le,hs.2.le⟩ _ [i,0] (by simp)
  have ht := TiltedDriftEstimate.clock_le F mat dx dt z M b hM he.self_of_nhds
    (fun i => (hcoeff i).1) h₁
  have hm := TiltedDriftEstimate.mixed_le F mat dx dt (dx 0) z M M b b hM hM hb
    a.smooth.contDiffAt (fun i => (mat_smooth hval i).differentiableAt (by simp)) he
    (fun i => (hcoeff i).1) (fun i => (hcoeff i).2) h₁ (h₁ 0) h₂
  let P : ℝ → ℝ → ℝ := fun t u => L (F (event t (y+u • ax 0)))
  have hspace (t u : ℝ) : HasDerivAt (P t) (L (dirDeriv F (dx 0) (event t (y+u • ax 0)))) u := by
    exact L.hasFDerivAt.comp_hasDerivAt u
      ((a.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u (space_line t u y))
  have htime : HasDerivAt (fun t => P t x) (L (dirDeriv F dt z)) s :=
    L.hasFDerivAt.comp_hasDerivAt s
      ((a.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (clock_line s _))
  have htspace : HasDerivAt (fun t => deriv (P t) x)
      (L (dirDeriv (dirDeriv F (dx 0)) dt z)) s := by
    simp_rw [(hspace _ x).deriv]
    have hd : ContDiff ℝ ∞ (dirDeriv F (dx 0)) :=
      (a.smooth.fderiv_right (by simp)).clm_apply contDiff_const
    exact L.hasFDerivAt.comp_hasDerivAt s
      ((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (clock_line s _))
  refine ⟨(hspace s x).differentiableAt,⟨htime.differentiableAt,?_⟩,
    ⟨htspace.differentiableAt,?_⟩⟩
  · rw [htime.deriv,← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by simpa using ht) (norm_nonneg _))
  · rw [htspace.deriv,← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by simpa using hm) (norm_nonneg _))

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_pressure_drifts

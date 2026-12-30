import MHDFourCusp.GraphCurrent

/-!
# Physical energy current for the three-dimensional MHD difference

At the state U we symmetrize the equation for a field W. All derivatives
of W combine to give its equation, leaving only first derivatives of the
background in the coefficient terms. For W = U - V the forcing is the
difference of the physical symbols applied to the spatial derivatives
of V. A mean value estimate on a fixed closed ball gives a quadratic
bound for the divergence. The local identity for a general forced
equation is retained separately for application to differentiated fields.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology
open PressureRows (HasD D)
open Divergence (dt dx spatial SolvesAt)
open scoped ContDiff

variable {U V W : Divergence.Field} {x : Point} {u w : State} {G A C c r : ℝ}
  {K : Set State}

/-- The first spatial index is longitudinal. -/
def current (U W : Divergence.Field) : Flux
  | .t => fun x => metric (U x) (W x) (W x)
  | .a => fun x => metric (U x) (symbol 0 (U x) (W x)) (W x)
  | .y i => fun x => metric (U x) (symbol i.succ (U x) (W x)) (W x)

def spaceForm (j : Fin 3) (u : State) : LocalEnergy.Form State :=
  (metric u).comp (symbol j u)

theorem spaceForm_symm (j : Fin 3) (hu : u ∈ Ω) (z w : State) :
    spaceForm j u z w = spaceForm j u w z :=
  (symbol_adj j hu z w).trans (metric_comm _ _ _)

theorem spaceForm_smooth (j : Fin 3) (hu : u ∈ Ω) :
    ContDiffAt ℝ ∞ (spaceForm j) u :=
  (metric_smooth hu).clm_comp (symbol_smooth j hu)

theorem current_smooth (hx : U x ∈ Ω) (hu : ContDiffAt ℝ 1 U x)
    (hw : ContDiffAt ℝ 1 W x) (j : Dir) : ContDiffAt ℝ 1 (current U W j) x := by
  have hm := ((metric_smooth hx).of_le (show (1:WithTop ℕ∞) ≤ ∞ by decide)).comp x hu
  have hf (k : Fin 3) :=
    ((spaceForm_smooth k hx).of_le (show (1:WithTop ℕ∞) ≤ ∞ by decide)).comp x hu
  cases j with
  | t => exact (hm.clm_apply hw).clm_apply hw
  | a => exact ((hf 0).clm_apply hw).clm_apply hw
  | y i => exact ((hf i.succ).clm_apply hw).clm_apply hw

theorem current_periodic {y : Point} (hu : Function.Periodic U y)
    (hw : Function.Periodic W y) (j : Dir) : Function.Periodic (current U W j) y := by
  intro z
  cases j <;> simp only [current,hu z,hw z]

/-- A common bound on the three spatial columns of the physical derivative. -/
def SpatialBound (U : Divergence.Field) (x : Point) (G : ℝ) : Prop :=
  ∀ j, ‖spatial U x j‖ ≤ G

/-- The left side of the physical equation for W with coefficients
frozen at U(x). -/
def forcing (U W : Divergence.Field) (x : Point) :=
  residual (U x) (fderiv ℝ W x dt) (spatial W x)

def variation (M : State → LocalEnergy.Form State) (U W : Divergence.Field)
    (x v : Point) := fderiv ℝ M (U x) (fderiv ℝ U x v) (W x) (W x)

def coefficientTerm (U W : Divergence.Field) (x : Point) :=
  variation metric U W x dt + ∑ j, variation (spaceForm j) U W x (dx j)

private theorem derivative_form {M : State → LocalEnergy.Form State}
    (hM : DifferentiableAt ℝ M (U x))
    (hs : ∀ z w, M (U x) z w = M (U x) w z)
    (hu : DifferentiableAt ℝ U x) (hw : DifferentiableAt ℝ W x) (v : Point) :
    fderiv ℝ (fun p => M (U p) (W p) (W p)) x v =
      variation M U W x v + 2 * M (U x) (fderiv ℝ W x v) (W x) := by
  have hm := HasD.comp (f := U) (k := M) (HasD.eval hM (D v U x)) (HasD.eval hu v)
  have h := ((hm.apply (HasD.eval hw v)).apply (HasD.eval hw v)).value
  simp only [D,ContinuousLinearMap.add_apply] at h
  rw [h,hs (W x) (fderiv ℝ W x v)]
  unfold variation
  ring

private theorem spatial_sum (U W : Divergence.Field) (x : Point) :
    spaceDiv (current U W) x = ∑ j : Fin 3,
      fderiv ℝ (fun p => spaceForm j (U p) (W p) (W p)) x (dx j) := by
  rw [Fin.sum_univ_succ]
  rfl

/-- The exact local identity for a field with a prescribed source.
The spatial symmetry eliminates all derivatives of W outside forcing. -/
theorem balance (hx : U x ∈ Ω) (hu : DifferentiableAt ℝ U x)
    (hw : DifferentiableAt ℝ W x) :
    totalDiv (current U W) x = coefficientTerm U W x +
      2 * metric (U x) (forcing U W x) (W x) := by
  have ht : diagonal (current U W) .t x = variation metric U W x dt +
      2 * metric (U x) (fderiv ℝ W x dt) (W x) :=
    derivative_form ((metric_smooth hx).differentiableAt (by simp))
      (metric_comm _) hu hw dt
  have hj (j) := derivative_form ((spaceForm_smooth j hx).differentiableAt (by simp))
    (spaceForm_symm j hx) hu hw (dx j)
  rw [totalDiv,ht,spatial_sum]
  simp only [hj]
  simp only [Finset.sum_add_distrib,coefficientTerm,forcing,residual,spaceForm,
    ContinuousLinearMap.comp_apply,map_add,map_sum,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,spatial,← Finset.mul_sum]
  ring

/-- The inhomogeneous part of the difference equation involves only
the derivatives of V and the undifferentiated symbol difference. -/
theorem difference_equation (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x)
    (su : SolvesAt U x) (sv : SolvesAt V x) :
    forcing U (U-V) x =
      ∑ j, (symbol j (V x) - symbol j (U x)) (spatial V x j) := by
  have ht := su.2
  have hs := sv.2
  unfold residual at ht hs
  rw [forcing,residual]
  have he (j : Fin 3) : spatial (U-V) x j = spatial U x j - spatial V x j := by
    unfold spatial
    rw [fderiv_sub' hu hv]
    rfl
  simp only [fderiv_sub' hu hv,ContinuousLinearMap.sub_apply,he,map_sub,
    Finset.sum_sub_distrib]
  rw [eq_neg_of_add_eq_zero_left ht,eq_neg_of_add_eq_zero_left hs]
  abel

theorem weight_rest (l : Slot) : weight rest l = 1 := by
  rcases l with _ | j | k
  · norm_num [weight,gamma]
  · exact rho_rest
  · rfl

theorem metric_lower (h : ∀ l, 1/2 ≤ weight u l) (w : State) :
    1/2 * ‖w‖^2 ≤ metric u w w := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.mul_sum,metric_apply]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_eq_abs,sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (h i) (mul_self_nonneg _)

theorem form_bound {M : LocalEnergy.Form State} (hm : ‖M‖ ≤ A) (v w : State) :
    |M v w| ≤ A * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  exact ((M v).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    ((M.le_opNorm v).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) (norm_nonneg _))

def derivativeNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : State → E) (u : State) := ‖fderiv ℝ f u‖

theorem derivative_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : State → E} (h : derivativeNorm f u ≤ A) (v : State) :
    ‖fderiv ℝ f u v‖ ≤ A * ‖v‖ :=
  ((fderiv ℝ f u).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- Uniform norm bounds on the coefficients of the physical system.
Here A can be chosen independently of the particular solutions. -/
structure Coefficients (K : Set State) (A : ℝ) : Prop where
  one : 1 ≤ A
  positive : K ⊆ Ω
  metricNorm : ∀ u ∈ K, ‖metric u‖ ≤ A
  metricDeriv : ∀ u ∈ K, derivativeNorm metric u ≤ A
  symbolNorm : ∀ j, ∀ u ∈ K, ‖symbol j u‖ ≤ A
  symbolDeriv : ∀ j, ∀ u ∈ K, ‖fderiv ℝ (symbol j) u‖ ≤ A
  fluxDeriv : ∀ j, ∀ u ∈ K, derivativeNorm (spaceForm j) u ≤ A

private theorem bound_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hk : IsCompact K) {f : State → E} (h : ∀ u ∈ K, ContDiffAt ℝ ∞ f u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ K, ‖f u‖ ≤ B ∧ ‖fderiv ℝ f u‖ ≤ B := by
  have hc : ContinuousOn (fun u => ‖f u‖ + ‖fderiv ℝ f u‖) K := by
    intro u hu
    exact ((h u hu).continuousAt.norm.add
      (((h u hu).fderiv_right (m := 0) (by simp)).continuousAt.norm)).continuousWithinAt
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨|B|,abs_nonneg _,fun u hu => ?_⟩
  have hh := hB u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hh
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (hh.trans (le_abs_self _)),
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hh.trans (le_abs_self _))⟩

theorem coefficients (hk : IsCompact K) (ho : K ⊆ Ω) : ∃ A : ℝ, Coefficients K A := by
  obtain ⟨B,_,hB⟩ := bound_smooth hk (f := metric) fun _ hu => metric_smooth (ho hu)
  choose P hp hP using fun j => bound_smooth hk (f := symbol j)
    fun _ hu => symbol_smooth j (ho hu)
  choose Q hq hQ using fun j => bound_smooth hk (f := spaceForm j)
    fun _ hu => spaceForm_smooth j (ho hu)
  let A := max 1 (max B (max (∑ j, P j) (∑ j, Q j)))
  have hh : max 1 (max B (max (∑ j, P j) (∑ j, Q j))) ≤ A := le_rfl
  simp only [max_le_iff] at hh
  obtain ⟨ha,hb,h₁,h₂⟩ := hh
  have hl (j) := (Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)).trans h₁
  have hr (j) := (Finset.single_le_sum (fun i _ => hq i) (Finset.mem_univ j)).trans h₂
  exact ⟨A,ha,ho,fun u hu => (hB u hu).1.trans hb,fun u hu => (hB u hu).2.trans hb,
    fun j u hu => (hP j u hu).1.trans (hl j),fun j u hu => (hP j u hu).2.trans (hl j),
    fun j u hu => (hQ j u hu).2.trans (hr j)⟩

private theorem three_terms {E : Type} [NormedAddCommGroup E] {f : Fin 3 → E}
    (h : ∀ j, ‖f j‖ ≤ A) : ‖∑ j, f j‖ ≤ 3*A := by
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)).trans_eq (by simp)

private theorem variation_bound {M : State → LocalEnergy.Form State} {v : Point}
    (hm : derivativeNorm M (U x) ≤ A) (ha : 0 ≤ A) (h : ‖fderiv ℝ U x v‖ ≤ G) :
    |variation M U W x v| ≤ A*G*‖W x‖^2 := by
  have hf := (derivative_bound hm (fderiv ℝ U x v)).trans (mul_le_mul_of_nonneg_left h ha)
  exact (form_bound hf (W x) (W x)).trans_eq (by ring)

/-- Coefficient contribution in front of G |W|². -/
def backgroundCost (A : ℝ) := 3*A^2 + 3*A

/-- With the difference source included, there is a further 6 A². -/
def differenceCost (A : ℝ) := backgroundCost A + 6*A^2

namespace Coefficients
variable (h : Coefficients K A)
include h

theorem nonneg : 0 ≤ A := zero_le_one.trans h.one

/-- The bound on the time derivative is furnished by the equation. -/
theorem time_bound (hx : U x ∈ K) (su : SolvesAt U x)
    (gu : SpatialBound U x G) : ‖fderiv ℝ U x dt‖ ≤ 3*(A*G) := by
  have he := su.2
  unfold residual at he
  rw [eq_neg_of_add_eq_zero_left he,norm_neg]
  apply three_terms
  intro j
  exact ((symbol j (U x)).le_opNorm _).trans
    (mul_le_mul (h.symbolNorm j _ hx) (gu j) (norm_nonneg _) h.nonneg)

theorem coefficient_bound (hx : U x ∈ K) (su : SolvesAt U x)
    (gu : SpatialBound U x G) (W : Divergence.Field) :
    |coefficientTerm U W x| ≤ backgroundCost A * G * ‖W x‖^2 := by
  have ht := variation_bound (W := W) (h.metricDeriv _ hx) h.nonneg
    (h.time_bound hx su gu)
  have hs : |∑ j, variation (spaceForm j) U W x (dx j)| ≤ 3*(A*G*‖W x‖^2) := by
    rw [← Real.norm_eq_abs]
    apply three_terms
    intro j
    rw [Real.norm_eq_abs]
    exact variation_bound (h.fluxDeriv j _ hx) h.nonneg (gu j)
  exact ((abs_add_le _ _).trans (add_le_add ht hs)).trans_eq (by unfold backgroundCost; ring)

/-- Pointwise forced energy inequality, before specializing W to a
difference of solutions. The source can also be a commuted residual. -/
theorem forced (hx : U x ∈ K) (su : SolvesAt U x) (hu : DifferentiableAt ℝ U x)
    (hw : DifferentiableAt ℝ W x) (gu : SpatialBound U x G) :
    |totalDiv (current U W) x| ≤ backgroundCost A * G * ‖W x‖^2 +
      2*A * ‖forcing U W x‖ * ‖W x‖ := by
  rw [balance (h.positive hx) hu hw]
  apply (abs_add_le _ _).trans
  refine add_le_add (h.coefficient_bound hx su gu W) ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (form_bound (h.metricNorm _ hx) _ _)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- Convexity is used to compare the two symbols on the segment
joining the physical states at the event. -/
theorem symbol_change (hk : Convex ℝ K) (hu : u ∈ K) (hv : w ∈ K) (j : Fin 3) :
    ‖symbol j w - symbol j u‖ ≤ A*‖u-w‖ := by
  rw [norm_sub_rev u w]
  exact hk.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (symbol_smooth j (h.positive hy)).differentiableAt (by simp))
    (h.symbolDeriv j) hu hv

theorem forcing_bound (hk : Convex ℝ K) (hx : U x ∈ K) (hy : V x ∈ K)
    (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x)
    (su : SolvesAt U x) (sv : SolvesAt V x) (gv : SpatialBound V x G) :
    ‖forcing U (U-V) x‖ ≤ 3*(A*‖(U-V) x‖*G) := by
  rw [difference_equation hu hv su sv]
  apply three_terms
  intro j
  exact ((symbol j (V x) - symbol j (U x)).le_opNorm _).trans
    (mul_le_mul (h.symbol_change hk hx hy j) (gv j) (norm_nonneg _)
      (mul_nonneg h.nonneg (norm_nonneg _)))

theorem difference (hk : Convex ℝ K) (hx : U x ∈ K) (hy : V x ∈ K)
    (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x)
    (su : SolvesAt U x) (sv : SolvesAt V x)
    (gu : SpatialBound U x G) (gv : SpatialBound V x G) :
    |totalDiv (current U (U-V)) x| ≤ differenceCost A * G * ‖(U-V) x‖^2 := by
  have hw : DifferentiableAt ℝ (U-V) x := hu.sub hv
  have hf := h.forcing_bound hk hx hy hu hv su sv gv
  apply (h.forced hx su hu hw gu).trans
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.nonneg)) (norm_nonneg ((U-V) x))
  exact (add_le_add le_rfl hh).trans_eq (by unfold differenceCost; ring)

end Coefficients

/-- Uniform bounds used by the physical graph comparison. The constants
apply to every pair of solutions having values in the chosen set. -/
structure CurrentBounds (K : Set State) (c C : ℝ) : Prop where
  lower_pos : 0 < c
  upper_pos : 0 < C
  admissible : K ⊆ oblique
  lower : ∀ {U : Divergence.Field} {x}, U x ∈ K → ∀ W : Divergence.Field,
    c * ‖W x‖^2 ≤ current U W .t x
  upper : ∀ {U : Divergence.Field} {x}, U x ∈ K → ∀ W : Divergence.Field,
    current U W .t x ≤ C * ‖W x‖^2
  speed : ∀ {U : Divergence.Field} {x}, U x ∈ K → ∀ W : Divergence.Field,
    |current U W .a x| ≤ 7/4 * current U W .t x
  forced : ∀ {U W : Divergence.Field} {x G}, U x ∈ K →
    DifferentiableAt ℝ U x → DifferentiableAt ℝ W x → SolvesAt U x →
    0 ≤ G → SpatialBound U x G →
    |totalDiv (current U W) x| ≤ C * G * current U W .t x +
      C * ‖forcing U W x‖ * ‖W x‖
  difference_abs : ∀ {U V : Divergence.Field} {x G}, U x ∈ K → V x ∈ K →
    DifferentiableAt ℝ U x → DifferentiableAt ℝ V x → SolvesAt U x → SolvesAt V x →
    0 ≤ G → SpatialBound U x G → SpatialBound V x G →
    |totalDiv (current U (U-V)) x| ≤ C * G * current U (U-V) .t x

namespace CurrentBounds
variable (h : CurrentBounds K c C)
include h

theorem positive : K ⊆ Ω := fun _ hu => (h.admissible hu).1

theorem smooth (hx : U x ∈ K) (hu : ContDiffAt ℝ 1 U x) (hv : ContDiffAt ℝ 1 V x) :
    ∀ j, ContDiffAt ℝ 1 (current U (U-V) j) x :=
  current_smooth (h.positive hx) hu (hu.sub hv)

theorem difference (hx : U x ∈ K) (hy : V x ∈ K)
    (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x)
    (su : SolvesAt U x) (sv : SolvesAt V x)
    (hG : 0 ≤ G) (gu : SpatialBound U x G) (gv : SpatialBound V x G) :
    totalDiv (current U (U-V)) x ≤ C * G * current U (U-V) .t x :=
  (le_abs_self _).trans (h.difference_abs hx hy hu hv su sv hG gu gv)

theorem restrict {K' : Set State} (hs : K' ⊆ K) : CurrentBounds K' c C where
  lower_pos := h.lower_pos
  upper_pos := h.upper_pos
  admissible := hs.trans h.admissible
  lower := fun hx => h.lower (hs hx)
  upper := fun hx => h.upper (hs hx)
  speed := fun hx => h.speed (hs hx)
  forced := fun hx => h.forced (hs hx)
  difference_abs := fun hx hy => h.difference_abs (hs hx) (hs hy)

end CurrentBounds

private theorem convert_energy {D a b : ℝ} (hd : 2*D ≤ C) (hc : 0 ≤ C)
    (hg : 0 ≤ G) (ha : 0 ≤ a) (hb : 1/2 * a ≤ b) : D * G * a ≤ C * G * b := by
  calc
    _ = (2*D)*G*(1/2*a) := by ring
    _ ≤ C*G*(1/2*a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hg) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (mul_nonneg hc hg)

/-- On a compact convex set all constants come from the actual
symmetrizer and the three MHD symbols. -/
theorem current_bounds (hk : IsCompact K) (hv : Convex ℝ K) (ho : K ⊆ oblique)
    (hw : ∀ u ∈ K, ∀ l, 1/2 ≤ weight u l)
    (hs : ∀ u ∈ K, |u (v 0)| + ConeSpeed.speed u ≤ 7/4) :
    ∃ C > (0:ℝ), CurrentBounds K (1/2) C := by
  obtain ⟨A,h⟩ := coefficients hk (fun _ hu => (ho hu).1)
  let C := max (2*A) (max (2*backgroundCost A) (2*differenceCost A))
  have hl : max (2*A) (max (2*backgroundCost A) (2*differenceCost A)) ≤ C := le_rfl
  simp only [max_le_iff] at hl
  obtain ⟨h₁,h₂,h₃⟩ := hl
  have hA : A ≤ C := by linarith only [h₁,h.one]
  have hc : 0 < C := zero_lt_one.trans_le (h.one.trans hA)
  refine ⟨C,hc,by norm_num,hc,ho,?_,?_,?_,?_,?_⟩
  · intro U x hx W
    exact metric_lower (hw _ hx) _
  · intro U x hx W
    rw [current,sq,← mul_assoc]
    exact (le_abs_self _).trans (form_bound ((h.metricNorm _ hx).trans hA) _ _)
  · intro U x hx W
    exact (ConeSpeed.symbol_bound 0 (h.positive hx) (W x)).trans
      (mul_le_mul_of_nonneg_right (hs _ hx) (ConeSpeed.metric_nonneg (h.positive hx) _))
  · intro U W x G hx hu hw' su hg gu
    exact (h.forced hx su hu hw' gu).trans
      (add_le_add (convert_energy h₂ hc.le hg (sq_nonneg _) (metric_lower (hw _ hx) _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
          (norm_nonneg _)))
  · intro U V x G hx hy hu hv' su sv hg gu gv
    exact (h.difference hv hx hy hu hv' su sv gu gv).trans
      (convert_energy h₃ hc.le hg (sq_nonneg _) (metric_lower (hw _ hx) _))

/-- One fixed closed ball works for all small amplitudes. Its velocity
margin follows from √3 < 7/4 at the rest state. -/
theorem closed_ball :
    ∃ r > (0:ℝ), ∃ C > (0:ℝ), CurrentBounds (Metric.closedBall rest r) (1/2) C := by
  obtain ⟨d,hd,ho,hs⟩ := ConeSpeed.closed_ball_speed ConeSpeed.speed_margin
  have hw : ∀ᶠ u in 𝓝 rest, ∀ l, 1/2 < weight u l := by
    apply eventually_all.mpr
    intro l
    apply continuousAt_const.eventually_lt (MHD.weight_smooth rest_oblique.1 l).continuousAt
    rw [weight_rest]
    norm_num
  obtain ⟨s,hs',hw'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hw
  have sub := Metric.closedBall_subset_closedBall (x := rest) (min_le_left d s)
  refine ⟨min d s,lt_min hd hs',current_bounds (isCompact_closedBall _ _)
    (convex_closedBall _ _) (sub.trans ho) ?_ ?_⟩
  · exact fun _ hu l => (hw' (Metric.closedBall_subset_closedBall (min_le_right d s) hu) l).le
  · exact fun _ hu => (hs _ (sub hu) 0).le

end MHDFourCusp.MHD.CartesianEnergy
end

import MHDFourCusp.TiltedJointFiber
import FullCuspSine

/-!
# One-sided jets along a variable terminal time

Translate the entire graph down by the same physical time increment.
Differentiation of this translated graph costs no additional derivatives
of the increment. All uses of smoothness of the field are strictly
inside the regular region.
-/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et)
open scoped ContDiff

abbrev Base := Angles × ℝ

def slab (a b : ℝ) : Set Base := {x | x.2 ∈ Ioo a b}

def below (T : Angles → ℝ) (a b : ℝ) : Set X :=
  {v | 0 < v.1 ∧ v.1 < T v.2.1 ∧ v.2 ∈ slab a b}

def graph (T : Angles → ℝ) (x : Base) : X := (T x.1,x)

def inset (T : Angles → ℝ) (r : ℝ) (x : Base) : X := graph T x + r • et

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : Angles → ℝ} {a b τ B : ℝ} {f : X → E} {x : Base}

def terminal (T : Angles → ℝ) (f : X → E) (x : Base) : E :=
  limUnder (𝓝[<] (0 : ℝ)) (fun r => f (inset T r x))

theorem open_slab (a b : ℝ) : IsOpen (slab a b) :=
  isOpen_Ioo.preimage continuous_snd

theorem inset_eq (T : Angles → ℝ) (r : ℝ) (x : Base) :
    inset T r x = (T x.1 + r,x) := by
  simp [inset,graph,et]

theorem inset_mem (lo : ∀ z, τ < T z) {r : ℝ} (hr : r ∈ Ico (-τ) 0)
    (hx : x ∈ slab a b) : inset T r x ∈ below T a b := by
  rw [inset_eq]
  exact ⟨show 0 < T x.1 + r by linarith only [lo x.1,hr.1],
    add_lt_of_neg_right _ hr.2,hx⟩

theorem graph_smooth {n : WithTop ℕ∞} (g : ContDiff ℝ n T) :
    ContDiff ℝ n (graph T) := (g.comp contDiff_fst).prodMk contDiff_id

theorem inset_deriv (T : Angles → ℝ) (r : ℝ) (x : Base) :
    HasDerivAt (fun s => inset T s x) et r := by
  simpa only [inset,one_smul] using
    ((hasDerivAt_id' r).smul_const et).const_add (graph T x)

theorem uniform (hτ : 0 < τ) (lo : ∀ z, τ < T z)
    (smooth : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (bound : ∀ v ∈ below T a b, ‖fderiv ℝ f v‖ ≤ B) :
    TendstoUniformlyOn (fun r x => f (inset T r x)) (terminal T f) (𝓝[<] 0) (slab a b) ∧
    ∀ r ∈ Ico (-τ) 0, ∀ x ∈ slab a b, ‖terminal T f x - f (inset T r x)‖ ≤ B*(0-r) := by
  have inc (v) (hv : v ∈ Ico (-τ) 0) (u) (hu : u ∈ Icc (-τ) v) (y : slab a b) :
      ‖f (inset T v y.val) - f (inset T u y.val)‖ ≤ B*(v-u) := by
    have mem (s) (hs : s ∈ Icc u v) := inset_mem lo
      (show s ∈ Ico (-τ) 0 from ⟨hu.1.trans hs.1,hs.2.trans_lt hv.2⟩) y.property
    have step (s) (hs : s ∈ Icc u v) :
        HasDerivAt (fun t => f (inset T t y.val)) ((fderiv ℝ f (inset T s y.val)) et) s :=
      ((smooth _ (mem s hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        (inset_deriv T s y.val)
    have h := (convex_Icc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => f (inset T t y.val)) (C := B)
      (fun s hs => (step s hs).differentiableAt)
      (fun s hs => by
        rw [(step s hs).deriv]
        refine ((fderiv ℝ f (inset T s y.val)).le_opNorm et).trans ?_
        simpa [et,Prod.norm_def] using bound _ (mem s hs))
      (left_mem_Icc.mpr hu.2) (right_mem_Icc.mpr hu.2)
    rwa [Real.norm_eq_abs (v-u),abs_of_nonneg (sub_nonneg.mpr hu.2)] at h
  obtain ⟨g,l,e⟩ := StripNorm.uniform_trace (F := fun r (y : slab a b) => f (inset T r y.val))
    («ω» := fun r => B*r) (neg_lt_zero.mpr hτ) (continuous_const.mul continuous_id) (mul_zero B) inc
  have eq (x) (hx : x ∈ slab a b) : terminal T f x = g ⟨x,hx⟩ :=
    (l.tendsto_at ⟨x,hx⟩).limUnder_eq
  constructor
  · intro U hU
    filter_upwards [l U hU] with r hr x hx
    rw [eq x hx]
    exact hr ⟨x,hx⟩
  · intro r hr x hx
    rw [eq x hx]
    exact e r hr ⟨x,hx⟩

theorem terminal_deriv (hτ : 0 < τ) (lo : ∀ z, τ < T z)
    (g : ContDiff ℝ 1 T)
    (smooth : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (bound : ∀ v ∈ below T a b, ‖fderiv ℝ f v‖ ≤ B)
    (bound₂ : ∀ v ∈ below T a b, ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ B)
    (hx : x ∈ slab a b) :
    HasFDerivAt (terminal T f)
      ((terminal T (fderiv ℝ f) x).comp (fderiv ℝ (graph T) x)) x := by
  have smooth₁ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ f) v :=
    (smooth v hv).fderiv_right (by simp)
  have con := (uniform hτ lo smooth bound).1
  have rem := (uniform hτ lo smooth₁ bound₂).2
  have gg := graph_smooth g
  let D := fderiv ℝ (graph T)
  have hD : Continuous D := gg.continuous_fderiv le_rfl
  have hR : ∀ᶠ r in 𝓝[<] (0:ℝ), r ∈ Ico (-τ) 0 := Ico_mem_nhdsLT (neg_lt_zero.mpr hτ)
  have hY : ∀ᶠ y in 𝓝 x, y ∈ slab a b := (open_slab a b).mem_nhds hx
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[<] (0:ℝ))
    (f := fun r y => f (inset T r y))
    (f' := fun r y => (fderiv ℝ f (inset T r y)).comp (D y))
    (g' := fun y => (terminal T (fderiv ℝ f) y).comp (D y))
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro δ hδ
    have hs : ∀ᶠ r in 𝓝[<] (0:ℝ), B*(0-r)*(‖D x‖+1) < δ :=
      ((show Continuous (fun r : ℝ => B*(0-r)*(‖D x‖+1)) by fun_prop).continuousWithinAt
        (x := 0) (s := Iio 0)).eventually (gt_mem_nhds (by simpa using hδ))
    have hd : ∀ᶠ y in 𝓝 x, ‖D y‖ < ‖D x‖ + 1 :=
      hD.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [(hR.and hs).prod_mk (hY.and hd)] with q hq
    rcases hq with ⟨⟨hr,hs'⟩,hy,hd'⟩
    rw [dist_eq_norm,← ContinuousLinearMap.sub_comp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
      ((mul_le_mul (rem _ hr _ hy) hd'.le (norm_nonneg _)
        ((norm_nonneg _).trans (rem _ hr _ hy))).trans_lt hs')
  · filter_upwards [hR.prod_mk hY] with q hq
    have sf := ((smooth _ (inset_mem lo hq.1 hq.2)).differentiableAt (by simp)).hasFDerivAt
    exact sf.comp q.2 (((gg.differentiable le_rfl) q.2).hasFDerivAt.add_const (q.1 • et))
  · exact hY.mono (fun y hy => con.tendsto_at hy)

/-- Each derivative of the trace uses one more order of uniform control.
This theorem assumes no extension to an open neighborhood of the graph. -/
theorem terminal_smooth (n : ℕ) (hτ : 0 < τ) (lo : ∀ z, τ < T z)
    (g : ContDiff ℝ n T)
    (smooth : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (bound : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ n+1 → ‖iteratedFDeriv ℝ j f v‖ ≤ B) :
    ContDiffOn ℝ n (terminal T f) (slab a b) := by
  induction n generalizing E with
  | zero =>
    have bound₁ (v) (hv : v ∈ below T a b) : ‖fderiv ℝ f v‖ ≤ B := by
      simpa only [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] using bound v hv 1 le_rfl
    rw [Nat.cast_zero,contDiffOn_zero]
    apply (uniform hτ lo smooth bound₁).1.continuousOn
    filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr hτ)] with r hr y hy
    have h : Continuous (inset T r) := (graph_smooth g).continuous.add continuous_const
    exact ((smooth _ (inset_mem lo hr hy)).continuousAt.comp h.continuousAt).continuousWithinAt
  | succ n ih =>
    have sm₁ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ f) v :=
      (smooth v hv).fderiv_right (by simp)
    have shift (v) (hv : v ∈ below T a b) (j : ℕ) (hj : j ≤ n+1) :
        ‖iteratedFDeriv ℝ j (fderiv ℝ f) v‖ ≤ B := by
      rw [norm_iteratedFDeriv_fderiv]
      exact bound v hv _ (Nat.succ_le_succ hj)
    have first (v) (hv : v ∈ below T a b) : ‖fderiv ℝ f v‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_zero] using shift v hv 0 (Nat.zero_le _)
    have second (v) (hv : v ∈ below T a b) : ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ B := by
      have h := shift v hv (0 + 1) (Nat.succ_le_succ (Nat.zero_le _))
      rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at h
    rw [Nat.cast_succ] at g ⊢
    have derivative {y} (hy : y ∈ slab a b) :=
      terminal_deriv hτ lo (g.of_le (by simp)) smooth first second hy
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (open_slab a b)).mpr ⟨?_,by simp,?_⟩
    · intro y hy
      exact (derivative hy).differentiableAt.differentiableWithinAt
    · have next := ih (g.of_le (by simp)) sm₁ shift
      have dg := (graph_smooth g).fderiv_right (m := (n : WithTop ℕ∞)) le_rfl
      exact (next.clm_comp dg.contDiffOn).congr (fun _ hy => (derivative hy).fderiv)

#print axioms uniform
#print axioms terminal_deriv
#print axioms terminal_smooth
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end

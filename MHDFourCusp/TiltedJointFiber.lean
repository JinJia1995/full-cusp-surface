import MHDFourCusp.TiltedJointPackedLast
import MHDFourCusp.PressureTraceTaylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Longitudinal derivatives on a terminal tilted face

A label line need only be contained in the cell locally. In particular
a transverse coordinate may lie on a period seam. Smooth extensions
are used on individual regular slices, never on the limiting face.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open MaterialShrink (samples path_deriv smooth_on_slice)
open scoped ContDiff

variable {a b : Strip.Point 2} {s₀ T : ℝ}

def span (z : Icc a b) := Ioo (a 0 - z.val 0) (b 0 - z.val 0)

private theorem mem (z : Icc a b) {x : ℝ} (hx : x ∈ span z) :
    z.val + x • (Pi.single 0 1 : Strip.Point 2) ∈ Icc a b := by
  constructor
  · intro j
    by_cases h : j = 0
    · simp only [h,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      linarith only [hx.1]
    · simpa [Pi.single_apply,h] using z.property.1 j
  · intro j
    by_cases h : j = 0
    · simp only [h,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      linarith only [hx.2]
    · simpa [Pi.single_apply,h] using z.property.2 j

open scoped Classical in
def line (z : Icc a b) (x : ℝ) : Icc a b :=
  if hx : x ∈ span z then ⟨_,mem z hx⟩ else z

theorem line_eq {z : Icc a b} {x : ℝ} (hx : x ∈ span z) :
    (line z x).val = z.val + x • (Pi.single 0 1 : Strip.Point 2) := by simp [line,hx]

@[simp] theorem line_zero (z : Icc a b) : line z 0 = z := by
  by_cases h : 0 ∈ span z
  · exact Subtype.ext (by simp [line_eq h])
  · simp [line,h]

theorem line_cont (z : Icc a b) : ContinuousOn (line z) (span z) := by
  rw [continuousOn_iff_continuous_restrict]
  apply Continuous.subtype_mk
  change Continuous (fun x : span z => (line z x.val).val)
  rw [show (fun x : span z => (line z x.val).val) =
    (fun x : span z => z.val + x.val • (Pi.single 0 1 : Strip.Point 2)) from
      funext (fun x => line_eq x.property)]
  fun_prop

/-- A speed bound is used for the position only. In particular it is
not a bound on a quotient by the minimum spacing. -/
theorem position_limit {Y : Type*} [TopologicalSpace Y] (hT : s₀ < T)
    {φ : ℝ → Y → ℝ} {C : ℝ} (hc : ∀ s ∈ Ico s₀ T, Continuous (φ s))
    (hd : ∀ s ∈ Ico s₀ T, ∀ y, ∃ v, HasDerivAt (fun t => φ t y) v s ∧ |v| ≤ C) :
    ∃ P : Y → ℝ, Continuous P ∧ TendstoUniformly φ P (𝓝[<] T) ∧
      ∀ s ∈ Ico s₀ T, ∀ y, ‖P y - φ s y‖ ≤ C*(T-s) := by
  have inc (v) (hv : v ∈ Ico s₀ T) (u) (hu : u ∈ Icc s₀ v) (y : Y) :
      ‖φ v y - φ u y‖ ≤ C*(v-u) := by
    have step (s) (hs : s ∈ Icc u v) := hd s ⟨hu.1.trans hs.1,hs.2.trans_lt hv.2⟩ y
    have h := (convex_Icc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_deriv_le
      (f := fun t => φ t y) (C := C)
      (fun s hs => (step s hs).choose_spec.1.differentiableAt)
      (fun s hs => by
        rw [(step s hs).choose_spec.1.deriv,Real.norm_eq_abs]
        exact (step s hs).choose_spec.2)
      (left_mem_Icc.mpr hu.2) (right_mem_Icc.mpr hu.2)
    rwa [Real.norm_eq_abs (v-u),abs_of_nonneg (sub_nonneg.mpr hu.2)] at h
  obtain ⟨P,l,e⟩ := StripNorm.uniform_trace (F := φ) («ω» := fun r => C*r) hT
    (continuous_const.mul continuous_id) (mul_zero C) inc
  exact ⟨P,l.continuous (eventually_of_mem (Ico_mem_nhdsLT hT) hc),l,e⟩

variable {X D κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {L : Strip.Point 2 →L[ℝ] D} {e : κ → D} {t n : κ} {f : D → Frame.Q (Fin 2) X}

theorem along {β : List κ} {g g' : Icc a b → Frame.Q (Fin 2) X}
    (hT : s₀ < T) (hn : L (Pi.single 0 1) = e n)
    (near : ∀ s ∈ Ico s₀ T, ∀ y : Icc a b,
      ∀ᶠ x in 𝓝 (s • e t + L y.val), ContDiffAt ℝ ∞ f x)
    (h : TendstoUniformly (samples a b L e t f β) g (𝓝[<] T))
    (h' : TendstoUniformly (samples a b L e t f (β++[n])) g' (𝓝[<] T))
    {z : Icc a b} {x : ℝ} (hx : x ∈ span z) :
    HasDerivAt (g ∘ line z) (g' (line z x)) x := by
  refine hasDerivAt_of_tendstoUniformlyOn (s := span z) (g' := g' ∘ line z)
    isOpen_Ioo (h'.comp (line z)).tendstoUniformlyOn ?_
    (fun v _ => (h.comp (line z)).tendsto_at v) hx
  filter_upwards [Ico_mem_nhdsLT hT] with s hs u hu
  obtain ⟨w,hw,eq⟩ := smooth_on_slice (a := a) (b := b) (L := L) (v := s • e t) (near s hs)
  have pos (v) (hv : v ∈ span z) :
      s • e t + L (line z v).val = v • e n + (s • e t + L z.val) := by
    rw [line_eq hv,map_add,map_smul,hn]; abel
  have hg := eq (line z u)
  rw [pos u hu] at hg
  change HasDerivAt (fun v => Chain.mixed e β f (s • e t + L (line z v).val))
    (Chain.mixed e (β++[n]) f (s • e t + L (line z u).val)) u
  rw [pos u hu]
  apply (path_deriv e n β f (ContinuousLinearMap.id ℝ _) (s • e t + L z.val) u
    ⟨w,hw,hg⟩).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show u ∈ Ioo _ _ from hu)] with v hv
  simp only [pos v hv,ContinuousLinearMap.id_apply]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

import MHDFourCusp.MixedJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Smooth traces from bounds on all mixed derivatives

On the open rectangle the two derivatives of each mixed partial are
the next two entries of the array. Those bounds give a Lipschitz
extension of every entry. Continuity of the two extended neighbours
then identifies the differential on the closed side. This argument
gives all finite orders, with the same choice of traces throughout.

At the terminal time we use derivatives within the incoming strip.
The values of the extensions after that time play no role.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Mixed
open Set Filter Topology Commuted
open scoped ContDiff NNReal

/-- Time is the first coordinate and the label is the second. -/
def differential (u v : ℝ) : Point →L[ℝ] ℝ :=
  u • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem differential_apply (u v : ℝ) (z : Point) :
    differential u v z = u * z.1 + v * z.2 := rfl

private theorem differential_bound (u v : ℝ) : ‖differential u v‖ ≤ |u| + |v| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [differential_apply,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_eq_abs u,Real.norm_eq_abs v]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_snd_le z) (abs_nonneg _))

variable {f : Field} {z : Point} {E : Set Point}

private theorem label_smooth (hf : Smooth f z) (k : ℕ) : Smooth (label k f) z := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [label_succ']; exact D_smooth _ ih

theorem part_differential (hf : Smooth f z) (k m : ℕ) :
    fderiv ℝ (part k m f) z =
      differential (part k (m+1) f z) (part (k+1) m f z) := by
  have ht : part k (m+1) f z = fderiv ℝ (part k m f) z (1,0) := by
    rw [part,T_succ]
    rfl
  have ha : part (k+1) m f z = fderiv ℝ (part k m f) z (0,1) := by
    rw [part,label_succ',T_L m (label_smooth hf k)]
    rfl
  rw [ht,ha]
  apply ContinuousLinearMap.ext
  intro p
  have hp : p = p.1 • ((1:ℝ),(0:ℝ)) + p.2 • ((0:ℝ),(1:ℝ)) := by
    ext <;> simp
  rw [differential_apply]
  calc
    _ = fderiv ℝ (part k m f) z (p.1 • ((1:ℝ),(0:ℝ)) + p.2 • ((0:ℝ),(1:ℝ))) :=
      congrArg (fderiv ℝ (part k m f) z) hp
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring

private theorem extend_part (hc : Convex ℝ E) (hf : ∀ z ∈ E, Smooth f z)
    (hb : ∀ k m : ℕ, ∃ C : ℝ, ∀ z ∈ E, |part k m f z| ≤ C) (k m : ℕ) :
    ∃ F : Field, Continuous F ∧ EqOn F (part k m f) E := by
  obtain ⟨A,hA⟩ := hb k (m+1)
  obtain ⟨B,hB⟩ := hb (k+1) m
  let C : ℝ≥0 := ⟨|A|+|B|,by positivity⟩
  have hd (z) (hz : z ∈ E) : DifferentiableAt ℝ (part k m f) z :=
    (T_smooth m (label_smooth (hf z hz) k)).differentiableAt (by simp)
  have bound (z) (hz : z ∈ E) : ‖fderiv ℝ (part k m f) z‖₊ ≤ C := by
    rw [part_differential (hf z hz)]
    apply NNReal.coe_le_coe.mp
    exact (differential_bound _ _).trans
      (add_le_add ((hA z hz).trans (le_abs_self A)) ((hB z hz).trans (le_abs_self B)))
  obtain ⟨F,hF,he⟩ := (hc.lipschitzOnWith_of_nnnorm_fderiv_le hd bound).extend_real
  exact ⟨F,hF.continuous,he.symm⟩

/-- The array F contains one extension for each mixed derivative. -/
structure SmoothTrace (l τ a b : ℝ) (f : Field) (F : ℕ → ℕ → Field) : Prop where
  eq : ∀ k m, EqOn (F k m) (part k m f) (Ioo l τ ×ˢ Ioo a b)
  continuous : ∀ k m, Continuous (F k m)
  gradient : ∀ k m, ∀ z ∈ Ioc l τ ×ˢ Ioo a b,
    HasFDerivWithinAt (F k m) (differential (F k (m+1) z) (F (k+1) m z)) (Ioc l τ ×ˢ Ioo a b) z

variable {l τ a b : ℝ} {F : ℕ → ℕ → Field}

theorem exists_smooth_trace (hl : l < τ)
    (hf : ∀ z ∈ Ioo l τ ×ˢ Ioo a b, Smooth f z)
    (hb : ∀ k m : ℕ, ∃ C : ℝ, ∀ z ∈ Ioo l τ ×ˢ Ioo a b, |part k m f z| ≤ C) :
    ∃ F : ℕ → ℕ → Field, SmoothTrace l τ a b f F := by
  let S := Ioo l τ ×ˢ Ioo a b
  have hc : Convex ℝ S := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have ho : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have sub : Ioc l τ ×ˢ Ioo a b ⊆ closure S := by
    unfold S
    rw [closure_prod_eq,closure_Ioo hl.ne]
    exact Set.prod_mono Ioc_subset_Icc_self subset_closure
  choose F cont eq using extend_part hc hf hb
  have germ (k m : ℕ) (z) (hz : z ∈ S) : F k m =ᶠ[𝓝 z] part k m f :=
    eventually_of_mem (ho.mem_nhds hz) (fun _ hy => eq k m hy)
  refine ⟨F,eq,cont,?_⟩
  intro k m z _
  have hd : DifferentiableOn ℝ (F k m) S := by
    intro y hy
    have h : DifferentiableAt ℝ (part k m f) y :=
      (T_smooth m (label_smooth (hf y hy) k)).differentiableAt (by simp)
    exact (h.congr_of_eventuallyEq (germ k m y hy)).differentiableWithinAt
  have hcont : Continuous (fun y => differential (F k (m+1) y) (F (k+1) m y)) :=
    ((cont k (m+1)).smul continuous_const).add ((cont (k+1) m).smul continuous_const)
  refine (hasFDerivWithinAt_closure_of_tendsto_fderiv hd hc ho
    (fun _ _ => (cont k m).continuousWithinAt) ?_).mono sub
  refine (hcont.continuousWithinAt (s := S) (x := z)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [(germ k m y hy).fderiv_eq,part_differential (hf y hy),eq k (m+1) hy,eq (k+1) m hy]

namespace SmoothTrace
variable (h : SmoothTrace l τ a b f F)
include h

theorem smooth (k m : ℕ) : ContDiffOn ℝ ∞ (F k m) (Ioc l τ ×ˢ Ioo a b) := by
  have hu : UniqueDiffOn ℝ (Ioc l τ ×ˢ Ioo a b) := (uniqueDiffOn_Ioc l τ).prod isOpen_Ioo.uniqueDiffOn
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing k m with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (h.continuous k m).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
    refine ⟨fun hn => False.elim (by simp at hn),_,?_,h.gradient k m⟩
    exact ((ih k (m+1)).smul contDiffOn_const).add ((ih (k+1) m).smul contDiffOn_const)

variable {t y : ℝ}

theorem limit (hl : l < τ) (hy : y ∈ Ioo a b) (k m : ℕ) :
    Tendsto (fun s => part k m f (s,y)) (𝓝[<] τ) (𝓝 (F k m (τ,y))) := by
  have h₁ : Tendsto (fun s => (s,y)) (𝓝[<] τ) (𝓝 (τ,y)) :=
    (show Tendsto id (𝓝[<] τ) (𝓝 τ) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  refine ((h.continuous k m).continuousAt.tendsto.comp h₁).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hl] with s hs
  exact h.eq k m (show (s,y) ∈ Ioo l τ ×ˢ Ioo a b from ⟨hs,hy⟩)

theorem label_derivative (ht : t ∈ Ioc l τ) (hy : y ∈ Ioo a b) (k m : ℕ) :
    HasDerivAt (fun x => F k m (t,x)) (F (k+1) m (t,y)) y := by
  have hd : HasDerivAt (fun x => (t,x)) (0,1) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  have hg := (h.gradient k m (t,y) ⟨ht,hy⟩).comp_hasDerivWithinAt y
    (hd.hasDerivWithinAt (s := Ioo a b)) (fun _ hx => ⟨ht,hx⟩)
  simpa only [differential_apply,mul_zero,mul_one,zero_add,Function.comp_def]
    using hg.hasDerivAt (isOpen_Ioo.mem_nhds hy)

theorem time_derivative (ht : t ∈ Ioc l τ) (hy : y ∈ Ioo a b) (k m : ℕ) :
    HasDerivWithinAt (fun s => F k m (s,y)) (F k (m+1) (t,y)) (Ioc l τ) t := by
  have hd : HasDerivAt (fun s => (s,y)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have hg := (h.gradient k m (t,y) ⟨ht,hy⟩).comp_hasDerivWithinAt t (t := Ioc l τ ×ˢ Ioo a b)
    (hd.hasDerivWithinAt (s := Ioc l τ)) (fun _ hs => ⟨hs,hy⟩)
  simpa only [differential_apply,mul_zero,mul_one,add_zero,Function.comp_def] using hg

theorem top_time_derivative (hl : l < τ) (hy : y ∈ Ioo a b) (k m : ℕ) :
    HasDerivWithinAt (fun s => F k m (s,y)) (F k (m+1) (τ,y)) (Iic τ) τ :=
  (h.time_derivative (right_mem_Ioc.mpr hl) hy k m).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hl)

theorem iterated_label (ht : t ∈ Ioc l τ) (hy : y ∈ Ioo a b) (k m : ℕ) :
    iteratedDeriv k (fun x => F 0 m (t,x)) y = F k m (t,y) := by
  induction k generalizing y with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih =>
    have he : iteratedDeriv k (fun x => F 0 m (t,x)) =ᶠ[𝓝 y] fun x => F k m (t,x) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun _ hx => ih hx
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (h.label_derivative ht hy k m).deriv

/-- These are the mixed derivatives of the same field, even on the top.
We differentiate with respect to the label first. -/
theorem iterated_mixed (ht : t ∈ Ioc l τ) (hy : y ∈ Ioo a b) (k m : ℕ) :
    iteratedDerivWithin m (fun s => iteratedDeriv k (fun x => F 0 0 (s,x)) y) (Ioc l τ) t =
      F k m (t,y) := by
  induction m generalizing t with
  | zero =>
    rw [iteratedDerivWithin_zero]
    exact h.iterated_label ht hy k 0
  | succ m ih =>
    have hd := (h.time_derivative ht hy k m).congr_of_eventuallyEq
      (f₁ := iteratedDerivWithin m (fun s => iteratedDeriv k (fun x => F 0 0 (s,x)) y) (Ioc l τ))
      (eventually_of_mem self_mem_nhdsWithin (fun _ hs => ih hs)) (ih ht)
    rw [iteratedDerivWithin_succ]
    exact hd.derivWithin (uniqueDiffOn_Ioc l τ t ht)

end SmoothTrace

/-- A smooth extension up to the terminal time, equal to the prescribed
field on the entire open rectangle. -/
theorem smooth_trace (hl : l < τ) (hf : ∀ z ∈ Ioo l τ ×ˢ Ioo a b, Smooth f z)
    (hb : ∀ k m : ℕ, ∃ C : ℝ, ∀ z ∈ Ioo l τ ×ˢ Ioo a b, |part k m f z| ≤ C) :
    ∃ g : Field, EqOn g f (Ioo l τ ×ˢ Ioo a b) ∧ ContDiffOn ℝ ∞ g (Ioc l τ ×ˢ Ioo a b) := by
  obtain ⟨F,hF⟩ := exists_smooth_trace hl hf hb
  exact ⟨F 0 0,hF.eq 0 0,hF.smooth 0 0⟩

/-- For a finite list of scalar amplitudes, each coordinate may have
its own bounds. -/
theorem smooth_trace_pi {ι : Type*} [Fintype ι] {u : Point → ι → ℝ} (hl : l < τ)
    (hu : ∀ i, ∀ z ∈ Ioo l τ ×ˢ Ioo a b, Smooth (fun q => u q i) z)
    (hb : ∀ i, ∀ k m : ℕ, ∃ C : ℝ, ∀ z ∈ Ioo l τ ×ˢ Ioo a b,
      |part k m (fun q => u q i) z| ≤ C) :
    ∃ g, EqOn g u (Ioo l τ ×ˢ Ioo a b) ∧ ContDiffOn ℝ ∞ g (Ioc l τ ×ˢ Ioo a b) := by
  choose g he hg using fun i => smooth_trace hl (hu i) (hb i)
  exact ⟨fun q i => g i q,fun _ hq => funext fun i => he i hq,contDiffOn_pi.mpr hg⟩

/-- Coordinate version for a finite vector, including the Euclidean
state space of plane MHD when p is two. -/
theorem smooth_trace_vector {ι : Type*} [Fintype ι] {p : ENNReal} [Fact (1 ≤ p)]
    {u : Point → PiLp p (fun _ : ι => ℝ)} (hl : l < τ)
    (hu : ∀ z ∈ Ioo l τ ×ˢ Ioo a b, ContDiffAt ℝ ∞ u z)
    (hb : ∀ i, ∀ k m : ℕ, ∃ C : ℝ, ∀ z ∈ Ioo l τ ×ˢ Ioo a b,
      |part k m (fun q => u q i) z| ≤ C) :
    ∃ g, EqOn g u (Ioo l τ ×ˢ Ioo a b) ∧ ContDiffOn ℝ ∞ g (Ioc l τ ×ˢ Ioo a b) := by
  choose g he hg using fun i => smooth_trace (f := fun q => u q i) hl
    (fun q hq => (contDiffAt_piLp p).mp (hu q hq) i) (hb i)
  refine ⟨fun q => (WithLp.equiv p (ι → ℝ)).symm (fun i => g i q),?_,?_⟩
  · intro q hq
    exact PiLp.ext (fun i => he i hq)
  · exact (contDiffOn_piLp p).mpr hg

end MHDFourCusp.Mixed
end

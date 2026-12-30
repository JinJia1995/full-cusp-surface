import MHDFourCusp.TiltedMovingRoof

/-!
# A primitive of a uniformly converging joint field on a moving graph

Only the field is estimated in high norms. For its primitive one uses
the physical differential as a smooth function of that field and the
existing pointwise terminal rays. This avoids an artificial bound on
the value of the position far from the origin.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Angles → ℝ} {U : X → E} {Φ : X → ℝ} {A : E → X →L[ℝ] ℝ} {a b τ : ℝ}

omit [NormedSpace ℝ E] in
theorem primitive_deriv (hτ : 0 < τ) (lo : ∀ z, τ < T z) (g : ContDiff ℝ 1 T)
    (step : ∀ v ∈ below T a b, HasFDerivAt Φ (A (U v)) v)
    (values : ∀ x ∈ slab a b,
      Tendsto (fun r => Φ (inset T r x)) (𝓝[<] 0) (𝓝 (terminal T Φ x)))
    (jets : TendstoUniformlyOn (fun r x => U (inset T r x)) (terminal T U) (𝓝[<] 0) (slab a b))
    (reg : ContinuousOn (terminal T U) (slab a b))
    {x : Base} (hx : x ∈ slab a b) (cont : ContinuousAt A (terminal T U x)) :
    HasFDerivAt (terminal T Φ)
      ((A (terminal T U x)).comp (fderiv ℝ (graph T) x)) x := by
  let D := fderiv ℝ (graph T)
  let p := (𝓝[<] (0:ℝ)) ×ˢ 𝓝 x
  have gg := graph_smooth g
  have hD : Continuous D := gg.continuous_fderiv le_rfl
  have hR : ∀ᶠ r in 𝓝[<] (0:ℝ), r ∈ Ico (-τ) 0 := Ico_mem_nhdsLT (neg_lt_zero.mpr hτ)
  have hY : ∀ᶠ y in 𝓝 x, y ∈ slab a b := (open_slab a b).mem_nhds hx
  have second : Tendsto (fun w : ℝ × Base => w.2) p (𝓝 x) := tendsto_snd
  have sec : Tendsto (fun w : ℝ × Base => w.2) p (𝓝[slab a b] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨second,second.eventually hY⟩
  have seq : TendstoUniformlyOn (fun w : ℝ × Base => fun y => U (inset T w.1 y))
      (terminal T U) p (slab a b) := by
    intro V hV
    exact tendsto_fst.eventually (jets V hV)
  have fst := seq.tendsto_comp (reg x hx) sec
  have top := (reg x hx).tendsto.comp sec
  have comp : Continuous (fun w : (X →L[ℝ] ℝ) × (Base →L[ℝ] X) => w.1.comp w.2) :=
    continuous_fst.clm_comp continuous_snd
  have d := hD.continuousAt.tendsto.comp second
  have surf := comp.continuousAt.tendsto.comp ((cont.tendsto.comp top).prodMk_nhds d)
  have bulk := comp.continuousAt.tendsto.comp ((cont.tendsto.comp fst).prodMk_nhds d)
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[<] (0:ℝ))
    (f := fun r y => Φ (inset T r y))
    (f' := fun r y => (A (U (inset T r y))).comp (D y))
    (g' := fun y => (A (terminal T U y)).comp (D y))
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro δ hδ
    exact (surf.dist bulk).eventually (gt_mem_nhds (by simpa using hδ))
  · filter_upwards [hR.prod_mk hY] with q hq
    exact (step _ (inset_mem lo hq.1 hq.2)).comp q.2
      (((gg.differentiable le_rfl) q.2).hasFDerivAt.add_const (q.1 • FullSine.et))
  · exact hY.mono values

theorem primitive_smooth (n : ℕ) (hτ : 0 < τ) (lo : ∀ z, τ < T z)
    (g : ContDiff ℝ (n+1 : ℕ) T)
    (step : ∀ v ∈ below T a b, HasFDerivAt Φ (A (U v)) v)
    (values : ∀ x ∈ slab a b,
      Tendsto (fun r => Φ (inset T r x)) (𝓝[<] 0) (𝓝 (terminal T Φ x)))
    (jets : TendstoUniformlyOn (fun r x => U (inset T r x)) (terminal T U) (𝓝[<] 0) (slab a b))
    (reg : ContDiffOn ℝ n (terminal T U) (slab a b))
    (coef : ∀ x ∈ slab a b, ContDiffAt ℝ n A (terminal T U x)) :
    ContDiffOn ℝ (n+1 : ℕ) (terminal T Φ) (slab a b) := by
  rw [Nat.cast_succ] at g ⊢
  have d (x) (hx : x ∈ slab a b) := primitive_deriv hτ lo (g.of_le (by simp))
    step values jets reg.continuousOn hx (coef x hx).continuousAt
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (open_slab a b)).mpr ⟨?_,by simp,?_⟩
  · intro x hx
    exact (d x hx).differentiableAt.differentiableWithinAt
  · have row : ContDiffOn ℝ n (fun y => A (terminal T U y)) (slab a b) :=
      fun x hx => (coef x hx).comp_contDiffWithinAt x (reg x hx)
    have dg := (graph_smooth g).fderiv_right (m := (n : WithTop ℕ∞)) le_rfl
    exact (row.clm_comp dg.contDiffOn).congr fun x hx => (d x hx).fderiv

#print axioms primitive_deriv
#print axioms primitive_smooth
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end

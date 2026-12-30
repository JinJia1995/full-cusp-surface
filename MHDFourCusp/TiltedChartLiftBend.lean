import MHDFourCusp.TiltedChartLift

/-!
# Normal curvature of the physical lift on a closed fibre

Both differentiations use uniqueness on the closed label interval.
At its endpoints no agreement outside the pressure cell is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureRows (Chart db)
open scoped ContDiff

private theorem normal_line_deriv (s : ℝ) (z : Angles) (x : ℝ) :
    HasDerivAt (fun a : ℝ => atLabel s (Fin.cases a z)) db x := by
  have line : (fun a : ℝ => atLabel s (Fin.cases a z)) =
      fun a : ℝ => atLabel s (Fin.cases 0 z) + a • db := by
    funext a
    have shift : (Fin.cases a z : Strip.Point 2) =
        (Fin.cases (0:ℝ) z : Strip.Point 2) + a • (Pi.single 0 1 : Strip.Point 2) := by
      funext j
      cases j using Fin.cases <;> simp [Pi.single_apply]
    rw [shift,atLabel,map_add,map_smul,Cartesian.spatial_single,← add_assoc]
    rfl
  rw [line]
  simpa only [one_smul] using
    ((hasDerivAt_id' x).smul_const db).const_add (atLabel s (Fin.cases 0 z))

private theorem closed_deriv_eq {r x v w : ℝ} {f g : ℝ → ℝ}
    (hr : 0 < r) (hx : x ∈ Icc (-r) r) (eq : f =ᶠ[𝓝[Icc (-r) r] x] g)
    (hf : HasDerivAt f v x) (hg : HasDerivAt g w x) : v = w := by
  have hu := uniqueDiffOn_Icc (neg_lt_self hr) x hx
  rw [← hf.hasDerivWithinAt.derivWithin hu,← hg.hasDerivWithinAt.derivWithin hu]
  exact eq.derivWithin_eq (eq.eq_of_nhdsWithin hx)

/-- The normal Hessian of any smooth lift agreeing on the closed fibre
is exactly the double normal letter of the packed state, also at a wall. -/
theorem lifted_bend_eq {f : FullSine.X → ℝ} {t s l r : ℝ} {θ z : Angles}
    {q : Chart} {F : Point → Point}
    (hr : 0 < r) (hl : l ∈ Icc (-r) r)
    (smooth : ContDiffAt ℝ 2 f (t,θ,l))
    (near : ContDiffAt ℝ ∞ (state q ∘ F) (atLabel s (Fin.cases l z)))
    (eq : ∀ a ∈ Icc (-r) r, f (t,θ,a) = q.J (F (atLabel s (Fin.cases a z)))) :
    FullSchur.hess f (t,θ,l) FullSine.ea FullSine.ea =
      (jet [some 0,some 0] (state q ∘ F) (atLabel s (Fin.cases l z))).2.1.1 := by
  let L : ℝ → FullSine.X := fun a => (t,θ,a)
  let R := fun a : ℝ => atLabel s (Fin.cases a z)
  let J := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
  let v := fun a => fderiv ℝ f (L a) FullSine.ea
  let w := fun a => J (step (some 0) (state q ∘ F) (R a))
  have dL (a) : HasDerivAt L FullSine.ea a :=
    (hasDerivAt_const a t).prodMk ((hasDerivAt_const a θ).prodMk (hasDerivAt_id' a))
  have dR (a) : HasDerivAt R db a := normal_line_deriv s z a
  have hL : ∀ᶠ a in 𝓝 l, ContDiffAt ℝ 2 f (L a) :=
    (dL l).continuousAt.tendsto.eventually (smooth.eventually (by decide))
  have hR : ∀ᶠ a in 𝓝 l, ContDiffAt ℝ 1 (state q ∘ F) (R a) :=
    (dR l).continuousAt.tendsto.eventually
      ((near.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  have first : v =ᶠ[𝓝[Icc (-r) r] l] w := by
    filter_upwards [self_mem_nhdsWithin,(hL.and hR).filter_mono nhdsWithin_le_nhds] with a ha h
    have left : HasDerivAt (f ∘ L) (v a) a :=
      (h.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt a (dL a)
    have right : HasDerivAt (q.J ∘ F ∘ R) (w a) a :=
      J.hasFDerivAt.comp_hasDerivAt a
        ((h.2.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt a (dR a))
    refine closed_deriv_eq hr ha ?_ left right
    filter_upwards [self_mem_nhdsWithin] with b hb using eq b hb
  have df : ContDiffAt ℝ 1 (fderiv ℝ f) (L l) := smooth.fderiv_right (by norm_num)
  refine closed_deriv_eq hr hl first ?_ ?_
  · exact (ContinuousLinearMap.apply ℝ ℝ FullSine.ea).hasFDerivAt.comp_hasDerivAt l
      ((df.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt l (dL l))
  · have ds : DifferentiableAt ℝ (step (some 0) (state q ∘ F)) (R l) :=
      (step_smooth near (some 0)).differentiableAt (by simp)
    have dp := ds.hasFDerivAt.comp_hasDerivAt l (dR l)
    exact J.hasFDerivAt.comp_hasDerivAt l dp

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

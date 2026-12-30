import MHDFourCusp.TiltedChartTerminal
import FullCuspSine

/-!
# Uniform physical time compression on open late slices

The time jet has strictly negative spacing component uniformly near the
top. This rules out a vanishing total derivative of the packed state,
even for a clock whose off-ray regularity has not been specified. All
differentiation below is at times strictly before contact.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Topology Set
open FullBoundary (Problem Development)
open PressureRows (Chart)
open Divergence (dt)
open FullCover (Angles Slope qCos vSin rate)

variable {P : Problem 2 State} {u : Development P} {q : Chart} {F : Point → Point}
  {a b : Strip.Point 2} {G : Icc a b → ℝ} {i : Family} {T ε B κ : ℝ}

theorem Dynamics.late_rate (d : Dynamics u q F T G i ε B) (he : 0 < ε) (hT : 0 < T) :
    ∀ᶠ s in 𝓝[<] T, ∀ y : Icc a b,
      HasDerivAt (fun t => q.J (F (atLabel t y)))
        (deriv (fun t => q.J (F (atLabel t y))) s) s ∧
      deriv (fun t => q.J (F (atLabel t y))) s ≤ -(3/4)*(clockFactor i*ε) := by
  obtain ⟨_,_,_,_,v,_,_,diff,err,_⟩ := d
  have pos := mul_pos (clockFactor_pos i) he
  have fee : ∀ᶠ s : ℝ in 𝓝 T, B*(T-s) < clockFactor i*ε/4 :=
    (show ContinuousAt (fun t : ℝ => B*(T-t)) T by fun_prop).eventually_lt continuousAt_const
      (by simpa using div_pos pos (show (0:ℝ) < 4 by norm_num))
  filter_upwards [Ico_mem_nhdsLT hT,fee.filter_mono nhdsWithin_le_nhds] with s hs small
  intro y
  let V := jet [none] (state q ∘ F) (atLabel s y)
  have dv : |(v y).2.1.1 - V.2.1.1| ≤ B*(T-s) := by
    let w := v y - V
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans ((norm_snd_le w).trans (err s hs y)))
  have fall : V.2.1.1 ≤ -(3/4)*(clockFactor i*ε) := by
    linarith only [(abs_le.mp dv).1,(diff.rate y).1,small]
  have hd : DifferentiableAt ℝ (state q ∘ F) (atLabel s y) := by
    by_contra bad
    have zero : V = 0 := by
      change fderiv ℝ (state q ∘ F) (atLabel s y) dt = 0
      rw [fderiv_zero_of_not_differentiableAt bad,ContinuousLinearMap.zero_apply]
    have hz : V.2.1.1 = 0 := by rw [zero]; rfl
    linarith only [hz,fall,pos]
  have line : HasDerivAt (fun t => atLabel t y) dt s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const dt).add_const
      (Cartesian.spatial 2 y.val)
  have packed := hd.hasFDerivAt.comp_hasDerivAt s line
  let j := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
  have ray : HasDerivAt (fun t => q.J (F (atLabel t y))) V.2.1.1 s :=
    j.hasFDerivAt.comp_hasDerivAt s packed
  rw [ray.deriv]
  exact ⟨ray,fall⟩

theorem torus_rate_upper (hκ : 0 < κ) (sm : κ ≤ 1/12)
    {p : Slope} (hp : ‖p‖ ≤ κ) (y : Angles) :
    rate (qCos κ) vSin p y ≤ 3/2 := by
  have bound := (le_abs_self _).trans ((abs_real_inner_le_norm p (vSin y)).trans
    (mul_le_mul hp (FullCover.vSin_norm y) (norm_nonneg _) hκ.le))
  unfold rate
  linarith only [FullCover.qCos_nonpos hκ y,bound,sm]

/-- Agreement is required only near the current, strictly interior
time. In particular the physical spacing need not be defined by a
smooth extension across the top. -/
theorem physical_late_rate {J : ℝ → ℝ} {f : FullSine.X → ℝ} {s g l : ℝ} {θ : Angles}
    (he : 0 < ε) (hg : 0 < g) (up : g ≤ 3/2)
    (smooth : DifferentiableAt ℝ f (s*g,θ,l))
    (same : ∀ᶠ t in 𝓝 s, f (t*g,θ,l) = J t)
    (late : HasDerivAt J (deriv J s) s ∧ deriv J s ≤ -(3/4)*(clockFactor i*ε)) :
    fderiv ℝ f (s*g,θ,l) FullSine.et ≤ -(clockFactor i*ε/2) := by
  have line : HasDerivAt (fun t : ℝ => (t*g,θ,l)) (g • FullSine.et) s := by
    simpa [FullSine.et] using
      ((hasDerivAt_id' s).mul_const g).prodMk (hasDerivAt_const s (θ,l))
  have df : HasDerivAt (fun t : ℝ => f (t*g,θ,l))
      (g * fderiv ℝ f (s*g,θ,l) FullSine.et) s := by
    simpa only [Function.comp_def,map_smul,smul_eq_mul] using
      smooth.hasFDerivAt.comp_hasDerivAt s line
  have eq := df.unique (late.1.congr_of_eventuallyEq same)
  apply le_of_mul_le_mul_left _ hg
  rw [eq]
  linarith only [late.2,mul_le_mul_of_nonneg_right up (mul_pos (clockFactor_pos i) he).le]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Dynamics.late_rate
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.torus_rate_upper
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.physical_late_rate

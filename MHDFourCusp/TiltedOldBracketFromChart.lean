import MHDFourCusp.TiltedBufferedEnergyRestart
import MHDFourCusp.CollarChartPullback
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Positive pressure spacing supplies the old pressure bracket in
physical coordinates. Label room gives the two endpoint margins
and the upper bound for spacing gives the lower pressure slope. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullBoundary Set Filter
open PressureRows (Chart D db HasD)
open PressureWord.Ordinary.CoreTrace (clockMap clockMap_shift_normal)
open scoped ContDiff Topology

theorem normalPoint_pressureLine (x : ℝ) (y : FullAtlas.Y 2) :
    pressureLine (normalPoint 0 y) x = normalPoint x y := by
  funext j
  cases j using Fin.cases <;> simp [pressureLine,normalPoint,Pi.single_apply]

theorem section_event_normal_shift (s x : ℝ) (y : FullAtlas.Y 2) :
    event s (normalPoint x y) = event s (normalPoint 0 y) + x • db := by
  simp only [event_normalPoint,FullAtlas.event,zero_smul,add_zero]
  change _ + x • Cartesian.e (some 0) + _ = _ + _ + x • Cartesian.e (some 0)
  abel

/-- The full closed physical interval is covered by a regular pressure
chart of positive spacing. The two bracket margins are in pressure
labels rather than in physical distances. -/
theorem old_restart_bracket_from_chart (u : Divergence.Field)
    (q : Chart) (R T : Space → ℝ) (a s c L U A B d δ M : ℝ) (g : Divergence.Point → ℝ)
    (y : FullAtlas.Y 2) (hLU : L < U)
    (hg : ∀ z (k : ℝ), g (z+k • db) = g z)
    (hγ : 0 < M) (hLow : L+c ≤ A-δ) (hHigh : B+δ ≤ U+c)
    (hSmooth : ∀ v ∈ Icc L U, PressureWord.Smooth q (clockMap a g (event s (normalPoint v y))))
    (hUpper : ∀ v ∈ Icc L U, q.J (clockMap a g (event s (normalPoint v y))) ≤ M)
    (hGerm : ∀ v ∈ Icc L U,
      let p := q.graph (clockMap a g (event s (normalPoint v y)))
      q.u =ᶠ[𝓝 p] u)
    (hLevel : ∀ v ∈ Icc L U, q.e.ℓ (q.U (clockMap a g (event s (normalPoint v y)))) = v+c)
    (hBand : let f := fun v => q.Φ (clockMap a g (event s (normalPoint v y)))
      ∀ x ∈ Icc (f L) (f U), R (normalPoint x y) = a+s*g (event s (normalPoint 0 y)) ∧
        T (normalPoint x y)-R (normalPoint x y) = d) :
    let f := fun v => q.Φ (clockMap a g (event s (normalPoint v y)))
    OldRestartBracket u R T q.e.ℓ a s (g (event s (normalPoint 0 y))) (normalPoint 0 y)
      (f L) (f U) A B d δ M⁻¹ := by
  let F := fun v => clockMap a g (event s (normalPoint v y))
  let τ := a+s*g (event s (normalPoint 0 y))
  let f := q.Φ ∘ F
  have hDf (v : ℝ) (hv : v ∈ Icc L U) : HasDerivAt f (q.J (F v)) v := by
    have hinner : HasDerivAt F db v := by
      have hh : F = fun x => F 0 + x • db := by
        funext x
        dsimp only [F]
        rw [section_event_normal_shift s x y,clockMap_shift_normal a g hg]
      rw [hh]
      simpa only [one_smul,zero_add] using ((hasDerivAt_const v (F 0)).add
        ((hasDerivAt_id' v).smul_const db))
    exact ((hSmooth v hv).graph.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hinner
  have hf : ContinuousOn f (Icc L U) := fun v hv =>
    (hDf v hv).continuousAt.continuousWithinAt
  have hLU' : f L < f U := by
    have hs := strictMonoOn_of_deriv_pos (convex_Icc L U) hf (fun v hv => by
      rw [interior_Icc] at hv
      rw [(hDf v (Ioo_subset_Icc_self hv)).deriv]
      exact (hSmooth v (Ioo_subset_Icc_self hv)).valid.positive)
    exact hs (left_mem_Icc.mpr hLU.le) (right_mem_Icc.mpr hLU.le) hLU
  let P := pressureOnLine u q.e.ℓ τ (normalPoint 0 y)
  have hmatch (v : ℝ) : q.graph (F v) = event τ (normalPoint (f v) y) :=
    section_chart_graph q a g s v y hg
  have hval (v : ℝ) (hv : v ∈ Icc L U) : P (f v) = v+c := by
    have h := (hGerm v hv).self_of_nhds
    change q.u (q.graph (F v)) = u (q.graph (F v)) at h
    change q.e.ℓ (u (event τ (pressureLine (normalPoint 0 y) (f v)))) = _
    rw [normalPoint_pressureLine,← hmatch,← h]
    exact hLevel v hv
  have hD (x : ℝ) (hx : x ∈ Icc (f L) (f U)) : M⁻¹ ≤ deriv P x := by
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hLU.le hf hx
    let p := event τ (normalPoint x y)
    have hp : q.graph (F v) = p := by rw [hmatch,he]
    have hs := hSmooth v hv
    have heq := hGerm v hv
    dsimp only at heq
    change q.u =ᶠ[𝓝 (q.graph (F v))] u at heq
    have hd : DifferentiableAt ℝ u p := by
      rw [← hp]
      exact (hs.physical.congr_of_eventuallyEq heq.symm).differentiableAt (by simp)
    have hline : HasDerivAt (fun x => event τ (normalPoint x y)) db x := by
      have hh : (fun x => event τ (normalPoint x y)) =
          fun v => event τ (normalPoint 0 y) + v • db :=
        funext (fun v => section_event_normal_shift τ v y)
      rw [hh]
      simpa only [one_smul,zero_add] using ((hasDerivAt_const x
        (event τ (normalPoint 0 y))).add ((hasDerivAt_id' x).smul_const db))
    have heD := ((q.e.ℓ.hasFDerivAt (x := u p)).comp p hd.hasFDerivAt).comp_hasDerivAt x hline
    have hpD : deriv P x = q.e.ℓ (D db u p) := by
      calc
        _ = deriv (fun x => q.e.ℓ (u (event τ (normalPoint x y)))) x := by
          congr 1
          funext t
          exact congrArg (fun w => q.e.ℓ (u (event τ w))) (normalPoint_pressureLine t y)
        _ = _ := heD.deriv
    have hnormal : q.e.ℓ (D db u p) = (q.J (F v))⁻¹ := by
      rw [← hp, D, ← heq.fderiv_eq]
      exact q.normalLabel_inv hs.valid
    rw [hpD,hnormal]
    exact (inv_le_inv₀ hγ hs.valid.positive).mpr (hUpper v hv)
  refine ⟨hLU',?_,?_,?_,hD⟩
  · intro x hx
    rw [normalPoint_pressureLine]
    exact hBand x hx
  · exact (hval L (left_mem_Icc.mpr hLU.le)).le.trans hLow
  · exact hHigh.trans (hval U (right_mem_Icc.mpr hLU.le)).ge

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.old_restart_bracket_from_chart

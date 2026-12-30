import MHDFourCusp.PressureResidueFullColumns

/-!
# Simultaneous limits of the four Cartesian columns

Use an arbitrary continuous limiting scale. At a regular point the
scale is one. At a zero of the spacing it is the remaining time.
This reduces the whole differential to the longitudinal column.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set Filter Topology
open PressureRows (Chart D db dy)
open PressureEnergy (Space event)
open scoped ContDiff

variable {q : Chart} {z : Space} {a T : ℝ} {w v : Q}
open Divergence (dt)

structure ColumnLimits (q : Chart) (z : Space) (T : ℝ) (r : ℝ → ℝ)
    (u b : State) (y : Fin 2 → State) : Prop where
  time : Tendsto (fun t => r t • fderiv ℝ q.u (q.graph (event t z)) dt) (𝓝[<] T) (𝓝 u)
  longitudinal : Tendsto (fun t => r t • fderiv ℝ q.u (q.graph (event t z)) db)
    (𝓝[<] T) (𝓝 b)
  transverse : ∀ j, Tendsto (fun t => r t • fderiv ℝ q.u (q.graph (event t z)) (dy j))
    (𝓝[<] T) (𝓝 (y j))

theorem ColumnLimits.matrix {r : ℝ → ℝ} {u b : State} {y : Fin 2 → State}
    (h : ColumnLimits q z T r u b y) :
    Tendsto (fun t => r t • fderiv ℝ q.u (q.graph (event t z))) (𝓝[<] T)
      (𝓝 (columns u b y)) :=
  limit_columns h.time h.longitudinal h.transverse

theorem trace_columns {r : ℝ → ℝ} {p : ℝ} {b : State} (ha : a < T)
    (hs : ∀ t ∈ Ico a T, Smooth q (event t z))
    (hw : Tendsto (path q [] z) (𝓝[<] T) (𝓝 w))
    (hv : Tendsto (path q [none] z) (𝓝[<] T) (𝓝 v))
    (he : (symbols q.e).RegularAt w)
    (hr : Tendsto r (𝓝[<] T) (𝓝 p))
    (hb : Tendsto (fun t => r t • fderiv ℝ q.u (q.graph (event t z)) db) (𝓝[<] T) (𝓝 b)) :
    ColumnLimits q z T r (p • v.1 - graphSpeed q w • b) b
      (fun j => p • w.2.2.2 j - w.2.1.2 j • b) := by
  have reg : ∀ᶠ t in 𝓝[<] T, Smooth q (event t z) := eventually_of_mem (Ico_mem_nhdsLT ha) hs
  refine ⟨?_,hb,?_⟩
  · have ht := (graphSpeed_cont he).tendsto.comp hw
    apply ((hr.smul hv.fst_nhds).sub (ht.smul hb)).congr'
    filter_upwards [reg] with t h
    change r t • (jet [none] (state q) (event t z)).1 -
      graphSpeed q (state q (event t z)) • (r t • D db q.u (q.graph (event t z))) =
      r t • D dt q.u (q.graph (event t z))
    rw [cartesian_time h,smul_sub,smul_comm (r t) (graphSpeed q _)]
  intro j
  have hK := tendsto_pi_nhds.mp hw.snd_nhds.fst_nhds.snd_nhds j
  have hW := tendsto_pi_nhds.mp hw.snd_nhds.snd_nhds.snd_nhds j
  apply ((hr.smul hW).sub (hK.smul hb)).congr'
  filter_upwards [reg] with t h
  change r t • q.W j (event t z) - q.K j (event t z) • (r t • D db q.u (q.graph (event t z))) =
    r t • D (dy j) q.u (q.graph (event t z))
  rw [cartesian_side h,smul_sub,smul_comm (r t) (q.K j _)]

/-- The Cartesian longitudinal derivative on the open positive-spacing set. -/
def longitudinalValue (q : Chart) (w : Q) : State :=
  w.2.1.1⁻¹ • q.e.vector (w.1,w.2.1.2) + w.2.2.1

theorem regular_longitudinal (ha : a < T) (hs : ∀ t ∈ Ico a T, Smooth q (event t z))
    (hw : Tendsto (path q [] z) (𝓝[<] T) (𝓝 w)) (hj : w.2.1.1 ≠ 0)
    (he : ContinuousAt q.e.vector (w.1,w.2.1.2)) :
    Tendsto (fun t => fderiv ℝ q.u (q.graph (event t z)) db) (𝓝[<] T)
      (𝓝 (longitudinalValue q w)) := by
  have hR := he.tendsto.comp (hw.fst_nhds.prodMk_nhds hw.snd_nhds.fst_nhds.snd_nhds)
  apply (((hw.snd_nhds.fst_nhds.fst_nhds.inv₀ hj).smul hR).add
    hw.snd_nhds.snd_nhds.fst_nhds).congr'
  filter_upwards [Ico_mem_nhdsLT ha] with t ht
  have h := (hs t ht).valid
  have hp := h.positive.ne'
  have hu := Chart.physical_quot (h.graph.differentiableAt (by decide))
    (h.solution.differentiableAt (by decide)) hp
  change (q.frame (event t z)).J⁻¹ • (q.frame (event t z)).R + (q.frame (event t z)).V =
    D db q.u (q.graph (event t z))
  have hJ : (q.frame (event t z)).J ≠ 0 := hp
  rw [← hu,PressureRows.Frame.quot,PressureRows.Frame.F,smul_add,inv_smul_smul₀ hJ]

theorem regular_finite (ha : a < T) (hs : ∀ t ∈ Ico a T, Smooth q (event t z))
    (hw : Tendsto (path q [] z) (𝓝[<] T) (𝓝 w)) (hj : w.2.1.1 ≠ 0)
    (he : ContinuousAt q.e.vector (w.1,w.2.1.2)) :
    ¬ Tendsto (fun t => ‖fderiv ℝ q.u (q.graph (event t z)) db‖) (𝓝[<] T) atTop := by
  intro hd
  have hn := (regular_longitudinal ha hs hw hj he).norm
  have hp := hn.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨_,h₁,h₂⟩ := (hp.and (hd.eventually (eventually_ge_atTop _))).exists
  exact (not_lt_of_ge h₂) h₁

theorem regular_matrix (ha : a < T) (hs : ∀ t ∈ Ico a T, Smooth q (event t z))
    (hw : Tendsto (path q [] z) (𝓝[<] T) (𝓝 w))
    (hv : Tendsto (path q [none] z) (𝓝[<] T) (𝓝 v))
    (hj : w.2.1.1 ≠ 0) (he : (symbols q.e).RegularAt w) :
    Tendsto (fun t => fderiv ℝ q.u (q.graph (event t z))) (𝓝[<] T)
      (𝓝 (columns (v.1 - graphSpeed q w • longitudinalValue q w) (longitudinalValue q w)
        (fun j => w.2.2.2 j - w.2.1.2 j • longitudinalValue q w))) := by
  have hb := regular_longitudinal ha hs hw hj he.R.continuousAt
  have h := trace_columns (r := fun _ => 1) (p := 1) (b := longitudinalValue q w)
    ha hs hw hv he tendsto_const_nhds (by simpa only [one_smul] using hb)
  simpa only [one_smul] using h.matrix

end MHDFourCusp.MHD.PressureWord.Sobolev
end

import MHDFourCusp.TiltedChartResidue
import MHDFourCusp.PressureCoordinateColumns
import MHDFourCusp.PlaneRate

/-!
# Full physical differential along a pressure path

Only the scalar spacing is differentiated along the path. The time
column of the Cartesian differential instead uses the pressure equation
at fixed labels. Consequently its regular part needs no limit of an
unscaled time jet, even for a tilted or moving path.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Topology
open PressureRows (Chart D db dy)
open Divergence (dt)
open Sobolev (columns graphSpeed pole poleMatrix conormal)

variable {q : Chart} {p : ℝ → Point} {T : ℝ} {w v : Q}

theorem state_time {x : Point} (h : Smooth q x) :
    (jet [none] (state q) x).1 = (ValueRate.rhs (symbols q.e) (state q x)).1 := by
  have he : (jet [none] (state q) x).1 = D dt q.U x :=
    (jet_linear h.packed (ContinuousLinearMap.fst ℝ State _) [none]).symm
  rw [he]
  change _ = -(q.frame x).G - (q.frame x).σ • (q.frame x).F
  exact h.valid.germ.self_of_nhds.values.2.trans (by rw [neg_smul]; abel)

/-- Simultaneous limit of all four columns with a common scalar
factor. Only the longitudinal column involves division by the spacing. -/
theorem scaled_matrix {r : ℝ → ℝ} {a : ℝ} {b : State}
    (hs : ∀ᶠ s in 𝓝[<] T, Smooth q (p s))
    (hw : Tendsto (fun s => state q (p s)) (𝓝[<] T) (𝓝 w))
    (he : (symbols q.e).RegularAt w)
    (hr : Tendsto r (𝓝[<] T) (𝓝 a))
    (hb : Tendsto (fun s => r s • D db q.u (q.graph (p s))) (𝓝[<] T) (𝓝 b)) :
    Tendsto (fun s => r s • fderiv ℝ q.u (q.graph (p s))) (𝓝[<] T)
      (𝓝 (columns (a • (ValueRate.rhs (symbols q.e) w).1 - graphSpeed q w • b) b
        (fun j => a • w.2.2.2 j - w.2.1.2 j • b))) := by
  refine Sobolev.limit_columns ?_ hb ?_
  · have ht := (Sobolev.graphSpeed_cont he).tendsto.comp hw
    have hu := ((ValueRate.rhs_smooth he).continuousAt.tendsto.comp hw).fst_nhds
    apply ((hr.smul hu).sub (ht.smul hb)).congr'
    filter_upwards [hs] with s h
    change r s • (ValueRate.rhs (symbols q.e) (state q (p s))).1 -
      graphSpeed q (state q (p s)) • (r s • D db q.u (q.graph (p s))) =
      r s • D dt q.u (q.graph (p s))
    rw [Sobolev.cartesian_time h,state_time h,smul_sub,smul_comm (r s) (graphSpeed q _)]
  intro j
  have hK := tendsto_pi_nhds.mp hw.snd_nhds.fst_nhds.snd_nhds j
  have hW := tendsto_pi_nhds.mp hw.snd_nhds.snd_nhds.snd_nhds j
  apply ((hr.smul hW).sub (hK.smul hb)).congr'
  filter_upwards [hs] with s h
  change r s • q.W j (p s) - q.K j (p s) • (r s • D db q.u (q.graph (p s))) =
    r s • D (dy j) q.u (q.graph (p s))
  rw [Sobolev.cartesian_side h,smul_sub,smul_comm (r s) (q.K j _)]

/-- A pole in the remaining path parameter, not a priori in the
Cartesian time coordinate. The left limit does not use the value at T. -/
theorem matrix_residue
    (hs : ∀ᶠ s in 𝓝[<] T, Smooth q (p s))
    (hw : Tendsto (fun s => state q (p s)) (𝓝[<] T) (𝓝 w))
    (he : (symbols q.e).RegularAt w) (hj : w.2.1.1 = 0)
    (hd : ∀ᶠ s in 𝓝[<] T, DifferentiableAt ℝ (q.J ∘ p) s)
    (hv : Tendsto (deriv (q.J ∘ p)) (𝓝[<] T) (𝓝 v.2.1.1))
    (hneg : v.2.1.1 < 0) :
    Tendsto (fun s => (T-s) • fderiv ℝ q.u (q.graph (p s))) (𝓝[<] T)
      (𝓝 (poleMatrix q w v)) ∧ poleMatrix q w v ≠ 0 := by
  have hJ : Tendsto (q.J ∘ p) (𝓝[<] T) (𝓝 0) := by
    rw [← hj]
    exact hw.snd_nhds.fst_nhds.fst_nhds
  have hi := (PlaneRate.ratio hJ hd hv).inv₀ (neg_ne_zero.mpr hneg.ne)
  have hb : Tendsto (fun s => (T-s) • D db q.u (q.graph (p s))) (𝓝[<] T)
      (𝓝 (pole q w v)) := by
    apply (hi.smul (residue hs hw he hj).1).congr'
    filter_upwards [hs] with s h
    rw [Function.comp_apply,smul_smul,inv_div,div_mul_cancel₀ _ h.valid.positive.ne']
  constructor
  · have h₀ : Tendsto (fun s => T-s) (𝓝[<] T) (𝓝 0) := by
      simpa only [sub_self] using
        (show Tendsto (fun s => s) (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds).const_sub T
    have hg : graphSpeed q w = q.e.speed (w.1,w.2.1.2) := by
      rw [graphSpeed,hj,zero_mul,sub_zero]
    rw [← Sobolev.poleMatrix_eq]
    simpa only [hg,zero_smul,zero_sub,neg_smul] using scaled_matrix hs hw he h₀ hb
  intro hz
  have hp : pole q w v = 0 := by
    have h := DFunLike.congr_fun hz db
    rw [poleMatrix,ContinuousLinearMap.smulRight_apply,Sobolev.conormal_db,one_smul] at h
    exact h
  have hR := he.R.continuousAt.tendsto.comp
    (hw.fst_nhds.prodMk_nhds hw.snd_nhds.fst_nhds.snd_nhds)
  have h₁ : q.e.ℓ (q.e.vector (w.1,w.2.1.2)) = 1 :=
    tendsto_nhds_unique_of_eventuallyEq (q.e.ℓ.continuous.continuousAt.tendsto.comp hR)
      tendsto_const_nhds (hs.mono fun _ h => h.valid.eigen.unit.self_of_nhds)
  have h₂ := congrArg q.e.ℓ hp
  rw [pole,map_smul,h₁,map_zero,smul_eq_mul,mul_one] at h₂
  exact inv_ne_zero (neg_ne_zero.mpr hneg.ne) h₂

/-- The range is precisely the line of the longitudinal residue:
the conormal evaluates to one on the longitudinal basis vector. -/
theorem matrix_rank_one (h : poleMatrix q w v ≠ 0) :
    Module.finrank ℝ (LinearMap.range (poleMatrix q w v).toLinearMap) = 1 := by
  have hr : LinearMap.range (poleMatrix q w v).toLinearMap =
      Submodule.span ℝ ({pole q w v} : Set State) := by
    ext z
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨conormal q w x,rfl⟩
    · rintro ⟨c,rfl⟩
      refine ⟨c • db,?_⟩
      change poleMatrix q w v (c • db) = c • pole q w v
      rw [map_smul,poleMatrix,ContinuousLinearMap.smulRight_apply,Sobolev.conormal_db,one_smul]
  have hp : pole q w v ≠ 0 := by
    intro hz
    apply h
    ext x
    simp [poleMatrix,hz]
  rw [hr,finrank_span_singleton hp]

/-- Physical derivative at a nonsingular limiting state. -/
def regularMatrix (q : Chart) (w : Q) : Point →L[ℝ] State :=
  let b := w.2.1.1⁻¹ • q.e.vector (w.1,w.2.1.2) + w.2.2.1
  columns ((ValueRate.rhs (symbols q.e) w).1 - graphSpeed q w • b) b
    (fun j => w.2.2.2 j - w.2.1.2 j • b)

theorem finite_matrix
    (hs : ∀ᶠ s in 𝓝[<] T, Smooth q (p s))
    (hw : Tendsto (fun s => state q (p s)) (𝓝[<] T) (𝓝 w))
    (he : (symbols q.e).RegularAt w) (hj : w.2.1.1 ≠ 0) :
    Tendsto (fun s => fderiv ℝ q.u (q.graph (p s))) (𝓝[<] T) (𝓝 (regularMatrix q w)) := by
  have hR := he.R.continuousAt.tendsto.comp
    (hw.fst_nhds.prodMk_nhds hw.snd_nhds.fst_nhds.snd_nhds)
  have hb : Tendsto (fun s => D db q.u (q.graph (p s))) (𝓝[<] T)
      (𝓝 (w.2.1.1⁻¹ • q.e.vector (w.1,w.2.1.2) + w.2.2.1)) := by
    apply (((hw.snd_nhds.fst_nhds.fst_nhds.inv₀ hj).smul hR).add
      hw.snd_nhds.snd_nhds.fst_nhds).congr'
    filter_upwards [hs] with s h
    have hp := h.valid.positive.ne'
    have hu := Chart.physical_quot (h.graph.differentiableAt (by simp))
      (h.physical.differentiableAt (by simp)) hp
    change (q.frame (p s)).J⁻¹ • (q.frame (p s)).R + (q.frame (p s)).V =
      D db q.u (q.graph (p s))
    have hJ : (q.frame (p s)).J ≠ 0 := hp
    rw [← hu,PressureRows.Frame.quot,PressureRows.Frame.F,smul_add,inv_smul_smul₀ hJ]
  simpa only [regularMatrix,one_smul] using
    scaled_matrix hs hw he (r := fun _ => 1) (a := 1) tendsto_const_nhds
      (b := w.2.1.1⁻¹ • q.e.vector (w.1,w.2.1.2) + w.2.2.1) (by simpa only [one_smul] using hb)

/-- Detecting blow-up needs no differentiability of the path. The
gauge detects divergence of the longitudinal column even when no
remaining-time asymptotic for the spacing has been established. -/
theorem matrix_diverges_iff
    (hs : ∀ᶠ s in 𝓝[<] T, Smooth q (p s))
    (hw : Tendsto (fun s => state q (p s)) (𝓝[<] T) (𝓝 w))
    (he : (symbols q.e).RegularAt w) :
    Tendsto (fun s => ‖fderiv ℝ q.u (q.graph (p s))‖) (𝓝[<] T) atTop ↔ w.2.1.1 = 0 := by
  constructor
  · intro hd
    by_contra hj
    have hn := (finite_matrix hs hw he hj).norm
    have hp := hn.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨_,h₁,h₂⟩ := (hp.and (hd.eventually (eventually_ge_atTop _))).exists
    exact (not_lt_of_ge h₂) h₁
  intro hj
  have hd := (residue hs hw he hj).2
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [hd.eventually (eventually_gt_atTop (‖q.e.ℓ‖ * (B * ‖db‖)))] with s h
  refine le_of_not_gt fun hB => (not_le.mpr h) ?_
  refine (le_abs_self _).trans ((q.e.ℓ.le_opNorm _).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (((fderiv ℝ q.u (q.graph (p s))).le_opNorm db).trans
      (mul_le_mul_of_nonneg_right hB.le (norm_nonneg db))) (norm_nonneg _)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.matrix_residue
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.matrix_rank_one
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.finite_matrix
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.matrix_diverges_iff

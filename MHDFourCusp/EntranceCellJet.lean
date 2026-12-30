import MHDFourCusp.EntranceCellSpectrum

/-!
# The regular variables as functions of weighted spatial derivatives

At each physical point use the reference weight m = J / ε. In
these units the pressure spacing is divided by J, while V and W
are multiplied by m. The formula is smooth at the limiting plane
jet. Its Lipschitz constant does not depend on the anchor or on ε.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.PressureRows (Eigen CartesianJet SpatialJet atJet complete input tilt pressureX
  pressureY complete_b complete_y rescale rescale_data)
open MHD.PressureWord (Q pack)

def readJet (i : Family) (v : SpatialJet) : Q :=
  pack (atJet (fixedSelection i).e (complete v))

theorem complete_smooth : ContDiff ℝ ∞ complete := by
  have hs (p : Space 2 →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun w : State => p.smulRight w) :=
    (ContinuousLinearMap.smulRightL ℝ (Space 2) State p).contDiff
  refine contDiff_fst.prodMk (((hs PressureRows.label).comp
    (contDiff_fst.comp contDiff_snd)).add ?_)
  exact ContDiff.sum fun j _ =>
    (hs (PressureRows.readY j)).comp ((contDiff_apply ℝ State j).comp
      (contDiff_snd.comp contDiff_snd))

theorem read_smooth (i : Family) : ContDiffAt ℝ ∞ (readJet i) (fixedSelection i).axisJet := by
  let a := fixedSelection i
  let v := complete a.axisJet
  have hc : ContDiffAt ℝ ∞ (fun q : CartesianJet => q) v := contDiffAt_id
  have hd (p : Space 2) : ContDiffAt ℝ ∞ (fun q : CartesianJet => q.2 p) v :=
    hc.snd.clm_apply contDiffAt_const
  have hx : ContDiffAt ℝ ∞ (pressureX a.e.ℓ) v :=
    a.e.ℓ.contDiff.contDiffAt.comp _ (hd db)
  have hp : pressureX a.e.ℓ v ≠ 0 := a.axis_pressure.trans_ne one_ne_zero
  have ht : ContDiffAt ℝ ∞ (tilt a.e.ℓ) v := contDiffAt_pi.mpr fun j =>
    (a.e.ℓ.contDiff.contDiffAt.comp v (hd (PressureRows.dy j))).neg.div hx hp
  have hi : input a.e.ℓ v = (rest,0) := by
    refine Prod.ext rfl ?_
    funext j
    change tilt a.e.ℓ (complete a.axisJet) j = 0
    simp only [tilt,a.axis_y,Pi.zero_apply,neg_zero,zero_div]
  have hr : ContDiffAt ℝ ∞ a.e.vector (input a.e.ℓ v) := by
    rw [hi]
    exact a.branch.smooth.self_of_nhds.2.1
  have hv : ContDiffAt ℝ ∞ (fun q => a.e.vector (input a.e.ℓ q)) v :=
    hr.comp v (hc.fst.prodMk ht)
  have hs : ContDiffAt ℝ ∞ (fun q => pack (atJet a.e q)) v :=
    hc.fst.prodMk (((hx.inv hp).prodMk ht).prodMk (((hd db).sub (hx.smul hv)).prodMk
      (contDiffAt_pi.mpr fun j => (hd (PressureRows.dy j)).add
        ((contDiffAt_pi.mp ht j).smul (hd db)))))
  exact hs.comp (f := complete) a.axisJet complete_smooth.contDiffAt

theorem read_axis (i : Family) : readJet i (fixedSelection i).axisJet = (rest,(1,0),0,0) := by
  rw [readJet,(fixedSelection i).axis_data]
  rfl

/-- Change of units on the packed variables. -/
def convert (ε J : ℝ) (v : Q) : Q :=
  (v.1,(J⁻¹ * v.2.1.1,v.2.1.2),(J/ε) • v.2.2)

theorem read_at (i : Family) {J : ℝ} (he : 0 < ε) (hj : 0 < J) (v : CartesianJet) :
    readJet i (weighted (J/ε) v) = convert ε J (pack (atJet (branch i ε) v)) := by
  change pack (atJet _ (rescale _ _)) = _
  rw [rescale_data (div_pos hj he).ne',branch,PressureRows.Eigen.scale_data _ he.ne']
  simp only [pack,convert,Prod.smul_mk]
  have heq (t : ℝ) : (J/ε)⁻¹*t = J⁻¹*(ε*t) := by field_simp
  rw [heq]
  rfl

/-- The same neighborhood works for the inverse theorem and for
comparison of all the regular variables. -/
structure Reading (i : Family) (δ M : ℝ) : Prop where
  radius : 0 < δ
  cost : 0 < M
  accepted : ∀ {ε m : ℝ} {v : CartesianJet}, (he : 0 < ε) → 0 < m →
    dist (weighted m v) (fixedSelection i).axisJet < δ →
      v ∈ ((fixedSelection i).scaled (ε := ε) he.ne').accepted
  lipschitz : ∀ {v w : SpatialJet}, dist v (fixedSelection i).axisJet < δ →
    dist w (fixedSelection i).axisJet < δ → dist (readJet i v) (readJet i w) ≤ M * dist v w

theorem reading (i : Family) : ∃ δ M, Reading i δ M := by
  obtain ⟨η,hη,ha⟩ := (fixedSelection i).tolerance
  obtain ⟨K,S,hS,hl⟩ := ((read_smooth i).of_le
    (show (1:WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨min η r,max 1 (K:ℝ),lt_min hη hr,zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro ε m v he hm hv
    exact (fixedSelection i).scaled_accepted he (ha hm (lt_min_iff.mp hv).1).1
  intro v w hv hw
  exact (hl.dist_le_mul v (hs (lt_min_iff.mp hv).2) w (hs (lt_min_iff.mp hw).2)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end MHDFourCusp.Terminal.EntranceCell
end

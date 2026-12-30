import MHDFourCusp.GeneralEntranceGerm

/-!
# A smooth physical inverse at every point, with true pressure spacing
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}

variable {m : ℝ} {q : Point}

open Cusp FullBoundary FullAtlas Regional
open CartesianEnergy (clock)
open PressureRows (db)
open Divergence (Field)
open Comparison (NearFaces Cylinder)
open MHDFourCusp.Terminal (LevelMap)
variable {V : Field} {k n : ℕ} {θ : FullCover.Angles}

open PressureRows (pressureX jetAt)

open Cusp.Cartesian
open PressureRows (forward)
open MHDFourCusp.Terminal (graph_coordinates)

open PressureRows (Eigen)


/-- A single magnetosonic branch may be used on the whole strip.
This existence assertion does not yet impose a uniform gap. -/
theorem has_row (i : Family) (hb : b ∈ fields) (he : 0 < ε) :
    ∃ E : Eigen, E.Magnetosonic i (background b) (ε*gauge i b) :=
  PressureRows.Eigen.magnetosonic i (background_oblique hb) (mul_ne_zero he.ne' (gauge_ne i hb))

structure PhysicalInverse (f : PressureRows.Chart) (z : State) (X Y : Divergence.Point)
    (G : ℝ) (k : ℕ) : Prop where
  atPoint : f.InverseAt (f.e.ℓ z) X
  smooth : ContDiffAt ℝ k f.Φ Y
  solution : ContDiffAt ℝ k f.u X
  right : forward f.u f.e.ℓ (f.e.ℓ z) X = Y
  left : f.graph Y = X
  state : f.U Y = f.u X
  positive : 0 < pressureX f.e.ℓ (jetAt f.u X)
  spacing : f.J Y = (pressureX f.e.ℓ (jetAt f.u X))⁻¹
  lower : G/2 < f.J Y
  upper : f.J Y < 2*G

theorem inverse_spacing {P G : ℝ} (hG : 0 < G)
    (hd : G*P ∈ Ioo (1/2:ℝ) 2) : 0 < P ∧ G/2 < P⁻¹ ∧ P⁻¹ < 2*G := by
  have hp := pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 1/2) hd.1) hG.le
  refine ⟨hp,?_,?_⟩
  · rw [← one_div,lt_div_iff₀ hp]
    linarith only [hd.2]
  · rw [← one_div,div_lt_iff₀ hp]
    linarith only [hd.1]

variable (h : Prepared c i b ε w r ρ B J t a x d R U z V N k n)
include h

theorem Prepared.inverse (hk : 2 ≤ k) (hu : u ∈ outerTimes t ε r) (hl : |l| < ρ/2)
    (θ : FullCover.Angles) (E : Eigen) (signed : E.ℓ = Pressure.row (ε*gauge i b)) :
    let m := oldMark i b ε a r ρ d U z V θ u l
    let X := surfacePoint i b ε a r d U z θ (u,m)
    let f := sectionChart i b ε a r ρ d U z V E
    PhysicalInverse f z X (event u l θ) (planeGap i b ε a r d U z (u,m)) k := by
  intro m X f
  have old := h.locate hu hl.le θ
  have hm : |m| < ρ := old.1
  have hq := inside_time h.inlet.band.amplitude hu (hm.trans h.width.2)
  have sm : ContDiffAt ℝ k V X :=
    (h.work _ (h.inlet.point_mem hu (hm.trans h.width.2) θ)).1
  have hd : planeGap i b ε a r d U z (u,m)*pressureX E.ℓ (jetAt V X) ∈ Ioo (1/2:ℝ) 2 := by
    rw [signed]
    exact h.change hu hm.le θ
  obtain ⟨pos,lo,hi⟩ := inverse_spacing (h.inlet.spacing_pos hq) hd
  have h₂ : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have dh := sm.differentiableAt (le_trans (by decide) h₂)
  obtain ⟨ψ,hψ,hc⟩ := PressureRows.Chart.inverse_of_smooth E (E.ℓ z) h₂ sm pos.ne'
  have eq : forward V E.ℓ (E.ℓ z) X = event u l θ :=
    (level_forward i b ε a r d U z V E signed θ u m).trans (by rw [show
      physicalLevel i b ε a r d U z V θ u m = l from old.2.1])
  rw [eq] at hc
  have val : ψ (event u l θ) = planePosition i b ε a r d U z (u,m) := by
    rw [← eq]
    exact hψ.anchor.trans (long_event _ _ _)
  have hp : ∀ᶠ Y in 𝓝 (event u l θ),
      E.ℓ ((PressureRows.Chart.mk V ψ E).U Y) = PressureRows.label Y + E.ℓ z := by
    rw [← eq]
    exact hψ.coordinate
  have agree := h.germ hu hl θ hc.continuousAt hm val E signed hp
  have inv : f.InverseAt (E.ℓ z) X := chart_move hψ sm.continuousAt (by rw [eq]; exact agree)
  have sp : f.J (event u l θ) = (pressureX E.ℓ (jetAt V X))⁻¹ := by
    rw [← eq]
    exact inv.spacing dh pos.ne'
  refine ⟨inv,hc.congr_of_eventuallyEq agree,sm,eq,?_,?_,pos,sp,lo.trans_eq sp.symm,sp.trans_lt hi⟩
  · rw [← eq]; exact inv.center
  · rw [← eq]; exact inv.state

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.has_row
#print axioms MHDFourCusp.MHD.General.inverse_spacing
#print axioms MHDFourCusp.MHD.General.Prepared.inverse

import MHDFourCusp.GeneralEntranceRays

/-!
# A common physical margin in time and in the incoming labels
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp FullBoundary
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w u y : ℝ} {φ : ℝ → State}
    {R G : ℝ → ℝ} {U : Profile} {a t x : Family → ℝ}
    {d : Family → Localization.Profile} {i : Family}

variable {N : ℕ}

/-- A fixed radius in label and time, valid up to the open upper face.
The strict physical margin leaves room for differentiating at the endpoints
of the incoming label interval. -/
structure EntranceBand (c : PlaneBounds) (i : Family) (b ε w B t a x : ℝ)
    (d : Localization.Profile) (R : ℝ → ℝ) (U : Profile) (N : ℕ) : Prop where
  amplitude : 0 < ε
  reach : ε^50 < w
  radius : |a-d.a₀|+w < c.r
  labels : |a|+w < c.A
  strip : ∀ u ∈ Ico (t-w) t, ∀ y, |y-a| ≤ w →
    0 < u ∧ (u,y) ∈ principal d 1 ε t c.A ∧ Attained R U i u y ∧
    0 < spacing (X U i) (u,y) ∧ Mixed.Bounds i U (X U i) (u,y) N 3 B ε ∧
    ‖U (graph (X U i) (u,y))-background b‖ ≤ B*ε ∧ |X U i (u,y)-x| < c.W

theorem EntranceBand.cylinder (h : EntranceBand c i b ε w B (t i) (a i) (x i) (d i) R U N)
    (hu : u ∈ Ico (t i-w) (t i-ε^50/2)) (hy : |y-a i| ≤ w)
    (v : FullCover.Angles) :
    FullAtlas.event u (X U i (u,y)) v ∈ Comparison.Cylinder c.W ε (t i) (x i) := by
  have q := h.strip _ ⟨hu.1,hu.2.trans (sub_lt_self _ (half_pos (pow_pos h.amplitude 50)))⟩ _ hy
  change 0 < Cartesian.time 2 _ ∧ Cartesian.time 2 _ < t i-ε^50/2 ∧
    |Cartesian.longitudinal 2 _-x i| ≤ c.W
  simp only [FullAtlas.time_event,FullAtlas.long_event]
  exact ⟨q.1,hu.2,q.2.2.2.2.2.2.le⟩

theorem PlaneResult.band (p : PlaneResult b φ ε ρ c d t a x l R G U)
    (he : 0 < ε) (reach : ε^50 < w) (low : |(d i).a₀| ≤ c.D)
    (width : c.C*ε+w < min 1 (min c.r (c.A-c.D)))
    (hB : 0 ≤ B) (small : (B+2)*w < c.W)
    (rays : ∀ q : Point, Attained R U i q.1 q.2 → c.s ≤ q.1 → |q.2| ≤ c.A →
      0 < spacing (X U i) q ∧ Mixed.Bounds i U (X U i) q N 3 B ε ∧
        ‖U (graph (X U i) q)-background b‖ ≤ B*ε) :
    EntranceBand c i b ε w B (t i) (a i) (x i) (d i) R U N := by
  have face := p.actual.face i
  have loc := face.location
  have wt := lt_min_iff.mp width
  have wa := lt_min_iff.mp wt.2
  have hw := (pow_pos he 50).trans reach
  have h₀ := abs_nonneg (x i-(d i).position ε)
  have h₁ := abs_nonneg (a i-(d i).a₀)
  have h₂ := abs_nonneg (t i-(d i).time ε)
  have side : |a i|+w < c.A := by
    linarith only [wa.2,low,h₀,h₂,loc,abs_sub_abs_le_abs_sub (a i) (d i).a₀]
  refine ⟨he,reach,by linarith only [wa.1,h₀,h₂,loc],side,?_⟩
  intro u hu y hy
  have late : (d i).time ε-1 ≤ u := by
    linarith only [wt.1,hu.1,h₀,h₁,loc,(abs_le.mp (le_refl |t i-(d i).time ε|)).1]
  have hs := face.late.trans late
  have pos := c.positive.2.1.trans_le hs
  have time := show u ∈ Ico 0 (t i) from ⟨pos.le,hu.2⟩
  have label : |y| ≤ c.A := by linarith only [abs_sub_abs_le_abs_sub y (a i),hy,side]
  have att := face.attained u y time label
  obtain ⟨hj,mix,near⟩ := rays (u,y) att hs label
  refine ⟨pos,⟨⟨late,hu.2⟩,abs_le.mp label⟩,att,hj,mix,near,?_⟩
  have dist := p.label_distance side.le time hy (fun z hz =>
    spacing_bound (rays (u,z) (face.attained _ _ time hz) hs hz).2.1)
  have main := p.central_distance time ((le_add_of_nonneg_right hw.le).trans side.le)
  apply lt_of_le_of_lt (abs_sub_le _ (X U i (u,a i)) _)
  linarith only [mul_le_mul_of_nonneg_left hy hB,dist,main,hu.1,small]

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.EntranceBand.cylinder
#print axioms MHDFourCusp.MHD.General.PlaneResult.band

import FullCuspGradientEstimate
import FullCuspGraphPlane
import FullCuspOutcome

/-! Uniform remainder for the full differential in physical coordinates.

For a bounded interval of scaled positions the same time collar and
the same error constant work for every admissible field and every
transverse line. The direction varies over the unit ball of space-time.
The conormal uses the terminal position derivative on a cut realizing
that line. -/
namespace Cusp.FullClock
open Set Cartesian Filter FullAtlas FullAtlas.Cuts FullMixed FullGraph SimpleWave
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E}
  {K ν C : ℝ}

namespace Foliation

variable (s : Foliation b J K ν C)

def positionDerivative (y : Y 2) : Coord →L[ℝ] ℝ :=
  let i := pick s.covered y
  fderiv ℝ ((s.c i).Pphys (s.m i)) (T s.covered y,y,(chart s.covered).center y)

def Gradient (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol)
    (L α F : ℝ) : Prop :=
  let G := s.geometry hτ hT tight
  let h := s.covered
  ∀ y, ∀ t ∈ Ico (T h y-α) (T h y), ∀ ζ : ℝ, |ζ| ≤ L →
    (∃ a, G.ScaledAt h F y t ζ a) ∧
    ∀ d : Space 2, ‖d‖ ≤ 1 →
      let R := s.positionDerivative y
      let r := Geometry.vector h y
      let m := G.mass h y t
      ‖m • fderiv ℝ (field h) (event t (G.shifted h y t ζ) y) d -
        (Geometry.factor h y ζ)⁻¹ •
          (Chart.conormal (Chart.velocity R) (Chart.slopes R) d • r)‖ ≤ F * Real.sqrt m

end Foliation

set_option maxHeartbeats 850000 in
theorem FrameData.gradient_uniform (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) (hC : 0 < C)
    (L : ℝ) (hL : 0 < L) :
    ∃ α F : ℝ, 0 < α ∧ 0 < F ∧
      ∀ {J : Init E} {K ν : ℝ} (s : Foliation b J K ν C), s.Gradient hτ hT tight L α F := by
  obtain ⟨D₀,hD₀,test⟩ := b.high_bound
  obtain ⟨M,hM,pieces⟩ := pieces_uniform b hτ hT
  let k := g.win.m/2
  let K₀ := g.win.M+g.win.m/2
  let B₀ := 4*g.ref.c
  let a₀ := g.ref.c/2
  let η := g.ref.lower*(g.win.r/2)^2/2
  have hk : 0 < k := half_pos g.win.lower
  have hK : 0 < K₀ := add_pos g.win.upper hk
  have hB : 0 < B₀ := mul_pos (by norm_num) g.ref.positive
  have ha : 0 < a₀ := half_pos g.ref.positive
  have hη : 0 < η := margin_pos g
  let α := min (min (τ/8/2) (η/(2*B₀)))
    (min 1 ((k/2/3 * (Real.sqrt (η/K₀))^3)/L)/B₀)
  let W := (D₀*(C/k)+C)/a₀
  let C₀ := max (max (Geometry.Scale.c₀ D₀ W L) (Geometry.Scale.c₁ D₀ W L K₀))
    (max (Geometry.Scale.c₂ D₀ W L C) (Geometry.Scale.c₃ D₀ W L K₀ C))
  have hW : 0 < W := by unfold W; positivity
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by unfold Geometry.Scale.c₀; positivity :
    0 < Geometry.Scale.c₀ D₀ W L) ((le_max_left _ _).trans (le_max_left _ _))
  let F := max C₀ (3*M + (1+3*M)*C₀ + (3*M*(L+(C/k+1)/a₀))*C)
  refine ⟨α,F,by unfold α; positivity,hC₀.trans_le (le_max_left _ _),?_⟩
  intro J K ν s
  let G := s.geometry hτ hT tight
  let h := s.covered
  have edge : G.Margin η := s.matchData.margin G rfl hτ hT s.narrow tight s.small
  have high := test s.matchData G
  have duration : G.collar η L = α := by
    rw [Geometry.collar,Geometry.duration,s.matchData.depth]
    rfl
  have err : G.scaledError D₀ L = C₀ := by
    rw [Geometry.scaledError,Geometry.drift,s.chartBound]
    rfl
  have err' : G.gradientError M C₀ L ≤ F := by
    rw [Geometry.gradientError,Geometry.scaleWidth,s.chartBound]
    exact le_max_right _ _
  intro y t ht ζ hz
  rw [← duration] at ht
  obtain ⟨now,small,a,ha',eq⟩ := G.scaled_label edge hL ht hz
  have scale := G.scaled_point high hD₀ hL now small hz ha' eq
  rw [err] at scale
  have expand : C₀*Real.sqrt (G.mass h y t) ≤ F*Real.sqrt (G.mass h y t) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  refine ⟨⟨a,scale.label,eq,scale.positive,scale.near_label.trans expand,
    scale.spacing.trans expand,scale.solution.trans expand,scale.axial.trans expand⟩,?_⟩
  intro d hd
  have jet := pieces s.matchData s.narrow
  have lift := s.matchData.liftAlong hτ hT s.narrow h y
  exact (G.gradient_column jet hM lift now small hz scale d hd).trans
    (mul_le_mul_of_nonneg_right err' (Real.sqrt_nonneg _))

end
end Cusp.FullClock
#print axioms Cusp.FullClock.FrameData.gradient_uniform

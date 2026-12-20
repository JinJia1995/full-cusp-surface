import FullCuspOutcome
import FullCuspUniformTrace

/-!
# Choosing the physical tube and terminal remainder before the datum

The geometric constants come from the common reference wave. For the
upper bound on the state derivative the construction of the separate
charts retained a single constant. These two facts allow the scalar
inversion bounds to be chosen before the perturbation.
-/
namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}


open FullAtlas FullAtlas.Cuts TerminalUpgrade
variable {K ν C : ℝ}

/-- A common family of estimates on the position of the moving minimum,
the derivative at nearby physical points and the signed terminal trace. -/
def Profiles {U : Space 2 → E} {T : Plane → ℝ} (Z : Chart U T)
    (r α ρ lo hi L F : ℝ) : Prop :=
  r < Z.R ∧ ∃ A X : Plane → ℝ → ℝ, ∀ y,
    X y (T y) = Z.location y ∧
    (∀ t ∈ Icc (T y-α) (T y), ∀ s ∈ Icc (T y-α) (T y),
      |X y t-X y s| ≤ L*|t-s|) ∧
    CuspBounds (T y-α) (T y) ρ lo hi (X y) (fun t x =>
      directional e (some 0) U (event t x y)) ∧
    (∀ t ∈ Icc (T y-α) (T y), A y t ∈ Ioo (-r) r ∧ X y t = Z.P 0 t y (A y t) ∧
      ∀ x ∈ Icc (-r) r, Z.P 1 t y (A y t) ≤ Z.P 1 t y x ∧
        (Z.P 1 t y x = Z.P 1 t y (A y t) ↔ x = A y t)) ∧
    ∀ z : ℝ, |z| < ρ → ∃ v, Tendsto (fun t => U (event t (Z.location y+z) y))
      (𝓝[<] (T y)) (𝓝 v) ∧
      ‖v-Z.Q 0 (T y) y (Z.center y) -
        signedCbrt z • (signedCbrt (6/Z.P 3 (T y) y (Z.center y)) •
          Z.Q 1 (T y) y (Z.center y))‖ ≤ F * |z|^(2/3:ℝ)

set_option maxHeartbeats 800000 in
theorem FrameData.uniform_profiles (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) (hC : 0 < C) :
    ∃ α ρ lo hi L F : ℝ, 0 < α ∧ 0 < ρ ∧ 0 < lo ∧ 0 < hi ∧ 0 < L ∧ 0 < F ∧
      ∀ {J : Init E} {K ν : ℝ} (s : Foliation b J K ν C),
        Profiles (chart s.covered) (g.win.r/2) α ρ lo hi L F := by
  obtain ⟨D₀,hD₀,test⟩ := b.high_bound
  let k := g.win.m/2
  let K₀ := g.win.M+g.win.m/2
  let B₀ := 4*g.ref.c
  let η := g.ref.lower*(g.win.r/2)^2/2
  have hk : 0 < k := half_pos g.win.lower
  have hK : 0 < K₀ := add_pos g.win.upper hk
  have hB : 0 < B₀ := mul_pos (by norm_num) g.ref.positive
  have hη : 0 < η := margin_pos g
  obtain ⟨lo,hi,hlo,hhi,scale⟩ := cusp_scale (half_pos hk) (half_pos hK)
    (half_pos g.ref.positive) hB (by positivity : 0 < 1/(‖ℓ‖+1)) hC
  let α := min (τ/8/2) (η/(2*B₀))
  let ρ := k/2/3 * (Real.sqrt (η/K₀))^3
  let L := C*(C/k)+C
  let F := Geometry.traceBound (k/6) D₀ C
  refine ⟨α,ρ,lo,hi,L,F,by unfold α; positivity,by unfold ρ; positivity,hlo,hhi,
    by unfold L; positivity,by unfold F Geometry.traceBound; positivity,?_⟩
  intro J K ν s
  let G := s.geometry hτ hT tight
  let h := s.covered
  have edge : G.Margin η := s.matchData.margin G rfl hτ hT s.narrow tight s.small
  have high := test s.matchData G
  have duration : G.duration η = α := by rw [Geometry.duration,s.matchData.depth];rfl
  have speed : G.speed = L := by rw [Geometry.speed,s.chartBound];rfl
  have sc : Geometry.RateConstants (G.k/2) (G.K/2) G.a G.B
      (1/(‖s.k.ℓ‖+1)) s.k.C lo hi := by
    rw [s.matchData.label,s.chartBound]
    exact scale
  have estimates := G.estimates_of_scale h edge sc
  refine ⟨G.inner,G.A h,G.X h,?_⟩
  intro y
  refine ⟨G.end_position h y,?_,?_,?_,?_⟩
  · rw [← duration,← speed]
    exact fun _ ht _ hs => G.X_lip_closed ht hs
  · rw [← duration]
    exact estimates y
  · rw [← duration]
    intro t ht
    have tc : t ∈ Geometry.last h y :=
      ⟨(sub_le_sub_left ((min_le_left _ _).trans (half_le_self s.k.depth.le)) _).trans ht.1,ht.2⟩
    exact ⟨G.interior_label tc,rfl,fun _ hx => G.minimal tc hx⟩
  · intro z hz
    have th := G.signed_terminal h edge high hD₀ y z hz
    rw [s.chartBound] at th
    exact th

end
end Cusp.FullClock

#print axioms Cusp.FullClock.FrameData.uniform_profiles

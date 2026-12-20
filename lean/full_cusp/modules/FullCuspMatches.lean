import FullCuspLift
import FullCuspAssembly

/-!
# Identifying the fields of the abstract construction

The identities pin down the functions used by all subsequent estimates.
The common bound is existential, since gluing never differentiates a
choice of maximizing cut.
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


structure Matches (b : FrameData g N center radius τ) (c : ∀ i : Parameter δ, Cut b J i)
    (m : ∀ i, (c i).graph.Graph) (G : FullAtlas.Separate (Parameter δ) 2 E) : Prop where
  rad : G.R = g.win.r
  base : G.b = baseTime w x₀ τ
  depth : G.d = τ/8
  label : G.ℓ = ℓ
  ref : G.ref = f x₀
  field : G.U = fun i => (c i).U
  top : G.H = fun i => (c i).H
  pos : G.P = fun i => (c i).P (m i)
  state : G.Q = fun i => (c i).Q (m i)

end
end Cusp.FullClock


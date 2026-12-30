import MHDFourCusp.GeneralPhysicalImpact

/-!
# Similarity limits in the physical time and pressure coordinates
-/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open FullAtlas (event)
open PressureRows (Eigen Args db)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (past since angle_in)
open PressureWord.Top.Joint.Fiber.Wave.Signed (derivative amplitude physicalColumn numerator covector residue)
open CartesianEnergy.FiniteLimit
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {i : Family} {n : ℕ} {b : PencilBounds} {c : IncomingBounds} {e : Eigen}
    {C : Set (PencilBounds × IncomingBounds)} {A B β ε t₀ : ℝ} {T Y L : Angles → ℝ}
    {Φ : X → ℝ} {F : X → PressureWord.Q} {G : X → X →L[ℝ] PressureWord.Q} {z : Angles}

/-- The similarity limit on a fixed physical ray. The column derivative R and
the two scalar coefficients are supplied by the physical pressure chart. -/
def CubicProfile (v : Development (Cauchy.problem S g)) (ε τ a d B : ℝ)
    (z : Angles) (Φ J : X → ℝ) (R : State) (m xc : ℝ → ℝ) : Prop :=
  let j := fun t w => J (t,z,w)
  let f := fun t w => Φ (t,z,w)
  let u := fun t w => v.sol (event t (f t w) z)
  let σ := fun t => Real.sqrt (d*(τ-t))
  let w := fun t s => m t + σ t*s
  Tendsto m (𝓝[<] τ) (𝓝 a) ∧
  (∀ t ∈ Ioo (τ-ε^50/16) τ, |m t| ≤ ε^8/4 ∧
    Tube.Minimizes (j t) (ε^8/2) (m t) ∧ xc t = f t (m t)) ∧
  Tendsto (fun t => j t (m t)/(τ-t)) (𝓝[<] τ) (𝓝 d) ∧
  ∀ Z : ℝ, 0 < Z →
    (∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc (-Z) Z, event t (f t (w t s)) z ∈ v.dom) ∧
    TendstoUniformlyOn (fun t s => j t (w t s)/(σ t)^2)
      (fun s => 1+3*B*s^2) (𝓝[<] τ) (Icc (-Z) Z) ∧
    TendstoUniformlyOn (fun t s => (f t (w t s)-f t (m t))/(σ t)^3)
      (fun s => s+B*s^3) (𝓝[<] τ) (Icc (-Z) Z) ∧
    TendstoUniformlyOn (fun t s => (σ t)⁻¹ • (u t (w t s)-u t (m t)))
      (fun s => s • R) (𝓝[<] τ) (Icc (-Z) Z)

theorem cubic_profile {k a : ℝ} {m xc : ℝ → ℝ} {w : Budget}
    (h : SimilarityTube v i w k ε T Φ F G z a m xc) :
    CubicProfile v ε (T z) a (-(G (0,z,a) et).2.1.1)
      (fderiv ℝ (slopeJ G) (z,a) (0,1)/6) z (Φ ∘ since T)
      (fun x => (F (since T x)).2.1.1) (G (0,z,a) ea).1 m xc := by
  obtain ⟨label,center,_,_,_,rate,_,limits⟩ := h
  refine ⟨label,?_,rate,limits⟩
  intro t ht
  obtain ⟨bound,_,minimal,place⟩ := center t ht
  exact ⟨bound,minimal,place⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.cubic_profile


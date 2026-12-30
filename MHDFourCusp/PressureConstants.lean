import MHDFourCusp.PressureHigh
import MHDFourCusp.LowerMass
import MHDFourCusp.LowerMatrixPrepared
import MHDFourCusp.PressureEmbedding

/-!
# Choosing constants on a compact magnetosonic range

The order threshold is chosen before the size of the tube in the
Sobolev estimate. The bound on the low derivatives needed for the
products can be fixed after the trial energy. Neither choice involves
the smallest spacing on the strip.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Closing
open Cusp Set
open PressureRows (Chart Eigen)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (sliceSup energy damping augmented vol EndSigns bigBound CollarData)
open LowerMatrix (Prepared)
open scoped ContDiff

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {V S δ₁ B C j J₀ T A I E Z O : ℝ} {e : Eigen} {W : Set Q}


/-- V bounds the upper curvature, L the compression coefficients,
S the product factors and j the spacing in the cutoff collar. -/
structure Constants (e : Eigen) (u : State) (r R D c₀ : ℝ) (K : Set Q)
    (δ₁ M H V L S j : ℝ) (N : ℕ) where
  high : ℝ
  high_pos : 0 ≤ high
  high_bound : Hierarchy.High e u r R D c₀ δ₁ V L S N high
  G : ℝ
  separation : LowerMatrix.Separation e K G
  L₁ : ℝ
  first : LowerMatrix.First e K D L L₁
  L₂ : ℝ
  large : 1 ≤ L₂
  rows : LowerRows.Range e K D L₂
  A : ℝ
  low : Recovery.Product.LowerUniform e K N (bigBound S R V L) A
  P : ℝ
  price_pos : 0 ≤ P
  full : Recovery.Product.Uniform e K N (bigBound S R V L) P
  collar : ℝ
  collar_pos : 0 ≤ collar
  edge : Hierarchy.CollarRange e K j collar
  products : 1 ≤ S
  order : 16 ≤ N
  exponent : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3

def Orders (e : Eigen) (u : State) (r R D c₀ : ℝ) (K : Set Q) (δ₁ M H : ℝ) :=
  ∃ n : ℕ, ∀ N ≥ n, ∀ V L S j : ℝ, 1 ≤ S → 0 < j →
    Nonempty (Constants e u r R D c₀ K δ₁ M H V L S j N)

theorem orders (g : Recovery.Bounds e u r R δ₁ B M H C K)
    (reg : NormalRows.Region (symbols e) K W) (dom : ∀ z ∈ K, z.1 ∈ Ω)
    (w₀ : Top.Controlled e u r R D Z) (hc : 0 < Z)
    (ge : Top.Envelope e u r O) (ho : 0 < O) (hD : 0 ≤ D) (c₀ : ℝ) :
    Orders e u r R D c₀ K δ₁ M H := by
  obtain ⟨n,hn⟩ := Hierarchy.large_order Z c₀
  refine ⟨max n 16,?_⟩
  intro N hN V L S j hS hj
  obtain ⟨h₁,h₂⟩ := hn N ((le_max_left _ _).trans hN)
  obtain ⟨Γ,hΓ,hg⟩ := Hierarchy.high_on_range g dom w₀ hc.le ge ho h₁ h₂ h₁.1 hD V L hS
  have hs (z) (hz : z ∈ K) := Top.form_smooth (dom z hz)
  obtain ⟨G,hg'⟩ := LowerMatrix.separation reg
  obtain ⟨L₁,hf⟩ := LowerMatrix.first reg dom D L
  obtain ⟨L₂,hL,hb⟩ := LowerRows.uniform reg.compact g.test.regular hs D
  have hu : 1 ≤ bigBound S R V L := hS.trans (le_max_left _ _)
  obtain ⟨A,_,ha⟩ := Recovery.Product.lower_uniform N g.compact hu g.test.regular
  obtain ⟨P,hP,hp⟩ := Recovery.Product.uniform N g.compact hu g.test.regular
  obtain ⟨Λ,hΛ,hl⟩ := Hierarchy.collar_uniform g.compact g.test hs hj
  exact ⟨⟨Γ,hΓ,hg,G,hg',L₁,hf,L₂,hL,hb,A,ha,P,hP,hp,Λ,hΛ,hl,hS,
    (le_max_right _ _).trans hN,h₂⟩⟩

theorem branch {i : Family} {d : ℝ} (he : e.Magnetosonic i u d) (hu : u ∈ oblique) :
    ∃ r > (0:ℝ), ∀ R : ℝ, ∃ δ₁ B M H C : ℝ, ∃ K : Set Q,
      Recovery.Bounds e u r R δ₁ B M H C K ∧ ∀ D c₀ : ℝ, 0 ≤ D →
        Orders e u r R D c₀ K δ₁ M H := by
  obtain ⟨r,hr,O,ho,ge,pack⟩ := Hierarchy.prepare he hu
  refine ⟨r,hr,fun R => ?_⟩
  obtain ⟨K,W,reg,dom,δ₁,B,M,H,C,g,steps⟩ := pack R
  refine ⟨δ₁,B,M,H,C,K,g,?_⟩
  intro D c₀ hD
  obtain ⟨Z,hz,h⟩ := steps D hD
  exact orders g reg dom h hz ge ho hD c₀

end MHDFourCusp.MHD.PressureWord.Closing
end

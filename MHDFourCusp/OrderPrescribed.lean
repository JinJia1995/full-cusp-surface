import MHDFourCusp.OrderSolution
import MHDFourCusp.GeneralPhysicalSupport

/-!
# Prescribed orders on the full ball and the fixed support subspace
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Comparison
open FullBoundary (Development)
open FullAtlas (event)
open FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData)
open CartesianEnergy.Sobolev (H embed representative supported_iff)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 1150
variable {I : Family → Set ℝ} {a α σ : Family → ℝ} {s : Schedule}
    {l : Layout I a} {A C ε ρ t : ℝ} {d : PlaneBounds}
    {r : Rank} {T X : SurfaceData} {m N P : ℕ}

/-- For every larger exponent use either the full open ball, or its relative
open ball with perturbations supported in the same longitudinal window. -/
def Layout.Balls (l : Layout I a) (s : Schedule) (r : Rank) (m N P : ℕ)
    (d : PlaneBounds) (A ρ ε : ℝ) : Prop :=
  ∀ Q ≥ P,
    IsOpen (Metric.ball (0 : H N) (ε^Q)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^Q) ∧
    (∀ Z ∈ Metric.ball (0 : H N) (ε^Q),
      l.Solution s r m d A ρ ε (representative (embed N Z))) ∧
    IsOpen (Metric.ball (0 : ↥(CartesianEnergy.Sobolev.supported N 1)) (ε^Q)) ∧
    (0 : ↥(CartesianEnergy.Sobolev.supported N 1)) ∈ Metric.ball (0 : ↥(CartesianEnergy.Sobolev.supported N 1)) (ε^Q) ∧
    ∀ Z ∈ Metric.ball (0 : ↥(CartesianEnergy.Sobolev.supported N 1)) (ε^Q),
      let ξ := representative (embed N Z.val)
      (∀ z : PressureEnergy.Space, 1 < |z 0| → ξ z = 0) ∧
      (∀ z : PressureEnergy.Space, 1 < |z 0| → datum 1 (l.datumFamily s) ε ξ z = background 1) ∧
      l.Solution s r m d A ρ ε ξ

theorem Layout.Realizes.balls (h : l.Realizes s m N P d A ρ (delta r (targets s)) ε)
    (ho : Strict r (targets s)) (he : 0 < ε) (hN : 2 ≤ N) :
    l.Balls s r m N P d A ρ ε := by
  intro Q hq
  have hp := pow_pos he Q
  refine ⟨Metric.isOpen_ball,Metric.mem_ball_self hp,fun _ hz => h.solution ho he hq hz,
    Metric.isOpen_ball,Metric.mem_ball_self hp,?_⟩
  intro Z hZ
  have hz := (supported_iff hN Z.val).mp Z.property
  refine ⟨hz,?_,h.solution ho he hq (Z := Z.val) hZ⟩
  intro z ht
  rw [datum,data,l.supported s (z 0) ht,hz z ht,smul_zero,add_zero,add_zero]

/-- The fixed pair is determined before the amplitude and the perturbation.
One threshold works for all orders with minimum adjacent gap at least δ. -/
theorem formation_orders (hop : ∀ i, IsOpen (I i)) (ha : ∀ i, a i ∈ I i)
    (hb : ∀ i, I i ⊆ Ioo (-1) 1) (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j)) :
    ∃ l : Layout I a, l.Pairs ∧ ∀ m : ℕ,
      ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
        ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
          ∀ δ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
          ∀ (r : Rank) (α : Family → ℝ) (h : ∀ i, Band (α i)), Strict r α →
            δ ≤ delta r α → ∀ b : Fixed,
            l.Balls (request b α h) r (max m 16) N P d A ρ ε := by
  obtain ⟨l,pairs,run⟩ := prescribed_orders hop ha hb hd
  refine ⟨l,pairs,?_⟩
  intro m
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := run m
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,get⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,all⟩ := get ρ hρ
  refine ⟨A,hA,?_⟩
  intro δ hδ
  obtain ⟨ε₀,hε₀,real⟩ := all δ hδ
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he r α h hs hle b
  exact (real ε he r α h hs hle b).balls hs he.1 (by omega)

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.Realizes.balls
#print axioms MHDFourCusp.MHD.General.Prescribed.formation_orders

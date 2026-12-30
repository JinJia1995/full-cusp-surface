import MHDFourCusp.GeneralSlabLimit
import MHDFourCusp.FormationBall

/-!
# Uniform lifespan on the full compatible Sobolev ball

Smoothness, pointwise divergence and spatial support are not
assumptions on the perturbation. Its representative is obtained
from the Hilbert space of compatible weak spatial derivatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9600
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp FullBoundary Set Filter Topology
open PressureEnergy (Space)
open CartesianEnergy (SmallData)
open CartesianEnergy.Sobolev (H words embed representative regularize regular_smooth
  regular_periods ball_data open_ball)
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] [CompactSpace I] {φ : I → ℝ → State} {D r : ℝ}

theorem scaled_slab_ball (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) (m : ℕ) (hm : 1 ≤ m)
    (hr : 0 < r) (safe : Slab.Safe r) :
    ∃ A ≥ (10:ℝ), ∃ C ≥ (0:ℝ), ∃ δ > (0:ℝ),
    ∀ T ≥ (1:ℝ), ∀ ε ∈ Ioc (0:ℝ) 1, T^(m+7)*ε < δ →
    ∀ b ∈ fields, ∀ p : I, ∀ N P : ℕ, m+10 ≤ N → 1 ≤ P →
    ∀ X ∈ Metric.ball (0 : H N) (ε^P),
      let ξ := representative (embed N X)
      ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
      (∀ x, Divergence.datumDiv ξ x = 0) ∧
      Slab.Classical (cauchyDatum b (φ p) ε ξ) b r T (A*T) C m := by
  obtain ⟨A,hA,C,hC,δ,hδ,get⟩ := scaled_slab h hf hs (m+1) (by omega)
    (half_pos hr) (safe.shrink (half_lt_self hr).le)
  refine ⟨A,hA,C,hC,δ,hδ,?_⟩
  intro T hT ε he low b hb p N P hN hP X hX ξ
  obtain ⟨weak,zero,small,reg,per,div,_⟩ := ball_data (by omega) he.1 hX
  have ht := zero_lt_one.trans_le hT
  have scale : 1 ≤ A*T := one_le_mul_of_one_le_of_one_le (by linarith only [hA]) hT
  have hd (x : Space) :
      Divergence.datumDiv (MaterialPath.datum (cauchyDatum b (φ p) ε ξ)) x = 0 := by
    have le : (1 : WithTop ℕ∞) ≤ (↑(N-2) : WithTop ℕ∞) := by
      exact_mod_cast (show 1 ≤ N-2 by omega)
    rw [cauchyDatum,CartesianEnergy.unwrap,divergence (h p) b ε (reg.differentiable le x)]
    exact div x
  let f := fun j => regularize j (embed N X)
  let g := fun j => cauchyDatum b (φ p) ε (f j)
  have init (x y) : Tendsto (fun j => g j x y) atTop (𝓝 (cauchyDatum b (φ p) ε ξ x y)) := by
    let z := Cartesian.joinSpace 2 (x,y)
    exact (tendsto_const_nhds (x := data b (φ p) ε (z 0))).add
      ((weak.uniform (α := []) (by simp; omega)).tendsto_at z)
  refine ⟨reg,per,div,Slab.limit hm hr ht hC scale safe hb init hd ?_⟩
  intro j
  have mass : SmallData N P ε (f j) := ⟨(weak.data j).1,(weak.data j).2.trans small.le⟩
  exact get T hT ε he low b hb p N P (by omega) hP _ (regular_smooth j _)
    (regular_periods j _) mass (weak.divergence (by omega) zero j)

/-- A single amplitude threshold on any prescribed finite slab,
independent of the background, the profile and the datum in the ball. -/
theorem prescribed_slab_ball (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) :
    ∃ r > (0:ℝ), Slab.Safe r ∧
    ∀ m : ℕ, 1 ≤ m → ∃ A ≥ (10:ℝ), ∃ C ≥ (0:ℝ), ∀ T > (0:ℝ),
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b ∈ fields, ∀ p : I, ∀ N P : ℕ, m+10 ≤ N → 1 ≤ P →
    IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
    ∀ X ∈ Metric.ball (0 : H N) (ε^P),
      let ξ := representative (embed N X)
      ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
      (∀ x, Divergence.datumDiv ξ x = 0) ∧
      Slab.Classical (cauchyDatum b (φ p) ε ξ) b r T (A*max 1 T) C m := by
  obtain ⟨r,hr,safe⟩ := Slab.safe_exists
  refine ⟨r,hr,safe,?_⟩
  intro m hm
  obtain ⟨A,hA,C,hC,δ,hδ,get⟩ := scaled_slab_ball h hf hs m hm hr safe
  refine ⟨A,hA,C,hC,?_⟩
  intro T _
  have near : ∀ᶠ ε in 𝓝 (0:ℝ), (max 1 T)^(m+7)*ε < δ :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,Ioc_mem_nhdsGT zero_lt_one] with
    ε low he b hb p N P hN hP
  obtain ⟨op,zero,_⟩ := open_ball (N := N) (by omega) he.1 P
  refine ⟨op,zero,?_⟩
  intro X hX
  obtain ⟨reg,per,div,slab⟩ := get _ (le_max_left _ T) ε he low b hb p N P hN hP X hX
  exact ⟨reg,per,div,slab.shorten (le_max_right _ _)⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.scaled_slab_ball
#print axioms MHDFourCusp.MHD.General.prescribed_slab_ball

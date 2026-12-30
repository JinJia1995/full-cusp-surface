import MHDFourCusp.PrefixCoreCosts
import MHDFourCusp.LowerCoreProjectedErrorOnPool
import MHDFourCusp.PressureVolume

/-! Fix the regular and bad error costs before selecting a normal multiplier. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord
open ClockVariation
open MHD.PressureRows (Chart)
open MHD.PressureEnergy (Box event)
open MHD.PressureWord.Recovery.Product (Composition lowerCost Data)
open scoped ContDiff

structure PrefixProjectedCosts (i : Family) (κ R U : ℝ) (N : ℕ) where
  P : ℝ
  D : ℝ
  p_nonneg : 0 ≤ P
  regular : ∀ z ∈ rangeSet κ (R+1), (symbols (fixedSelection i).e).RegularAt z
  derivatives : Products.Derivatives (rangeSet κ (R+1)) N D
    (CoreProjection.speedByResidual (fixedSelection i).e)
  samples : CoreProjection.SampleCosts (fixedSelection i).e (rangeSet κ (R+1)) N U P

theorem prefix_projected_costs {i : Family} {κ H U : ℝ} (hr : LowRadius i κ H)
    (hu : 0 ≤ U) (R : ℝ) (N : ℕ) :
    Nonempty (PrefixProjectedCosts i κ R U N) := by
  obtain ⟨s,_,_⟩ := hr.toRadius.region (zero_lt_one : 0 < (1:ℝ)) (R+1)
  have he : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  rw [he] at s
  have hr₁ : ∀ z ∈ rangeSet κ (R+1), (symbols (fixedSelection i).e).RegularAt z :=
    fun z hz => s.smooth z (s.inside hz)
  obtain ⟨P,hp⟩ := CoreProjection.uniform_sample_costs N s.compact hu hr₁
  obtain ⟨D,hd⟩ := CoreProjection.speedByResidual_finite_cost s.compact hr₁ N
  exact ⟨⟨P,D,hp.nonneg,hr₁,hd,hp⟩⟩

namespace PrefixProjectedCosts
variable {i : Family} {κ R U : ℝ} {N : ℕ}
variable (p : PrefixProjectedCosts i κ R U N)

def cost (G B : ℝ) := 3*lowerCost N U p.P + CoreProjection.twoPointBadCost N p.D G B

theorem at_slice {D D₂ A Λ : ℝ} {k : PrefixCosts i κ R D D₂ A Λ}
    {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c t B G C₀ : ℝ}
    (ready : k.Ready ψ b f ε c) (he : 0 < ε) (hε : ε ≤ 1)
    (heq : f.e = (fixedSelection i).e.scaled ε)
    (hG : 1 ≤ G) (hB : C₀ + 3 ≤ B) (hB₀ : 0 ≤ B)
    (ht : t ∈ Icc b.start b.stop)
    (hres : b.On (fun x => ∀ α : Word, α.length ≤ 13 →
      ‖(jet α (state f) x).2.2‖ ≤ (C₀+3)*ε^2))
    (hscale : Top.μ b f t ^ (1/10 : ℝ) ≤ G*ε)
    (hS : Hierarchy.sliceSup b f N B t)
    (d : ∀ z ∈ Icc b.lo b.hi, Data f N (Top.μ b f t) U (event t z)) :
    ∀ z ∈ Icc b.lo b.hi, ∀ α ∈ Hierarchy.lower N,
      LowerTest.weight (Top.μ b f t) α * LowerTest.projectedErrNorm f (event t z) α ≤
        p.cost G B *
          (LowerTest.major f ψ (k.ν₀/ε) N (Top.μ b f t) k.M k.H (event t z) +
            (Top.μ b f t) ^ (-(3:ℝ)/10) *
              Recovery.Product.size f N (Top.μ b f t) (event t z)) := by
  intro z hz α hα
  obtain ⟨hphys,hnorm,_⟩ := ready.normalized t ht z hz
  have hreg := p.regular _ hphys
  have hsmall (β : Word) (hβ : β.length ≤ 13) :
      ‖CoreProjection.hSlot (jet β (state f) (event t z))‖ ≤ B*ε :=
    (hres t ht z hz β hβ).trans
      ((mul_le_mul_of_nonneg_right hB (sq_nonneg ε)).trans
        (mul_le_mul_of_nonneg_left
          (show ε^2 ≤ ε by simpa using
            (pow_le_pow_of_le_one he.le hε (show 1 ≤ (2:ℕ) by decide))) hB₀))
  have h0 : ‖CoreProjection.hSlot (state f (event t z))‖ ≤ B := by
    have := hsmall [] (by decide)
    exact this.trans (mul_le_of_le_one_right hB₀ hε)
  exact LowerTest.projected_bound_on_pool (d z hz) k.constants.test hnorm
    he hε heq hreg hphys p.derivatives p.samples (hS z hz) hG hscale h0 hsmall hα

/-- The physical Data uses exactly the original EndSigns/compression
slope estimate. Its constant depends on the pre-threshold k.S. -/
theorem at_actual_slice {i : Family} {κ R D D₂ A Λ : ℝ} {N : ℕ}
    {k : PrefixCosts i κ R D D₂ A Λ} {ψ : ℝ → ℝ}
    {b : Box} {f : PressureRows.Chart} {ε c t B G C₀ V : ℝ}
    (p : PrefixProjectedCosts i κ R (Hierarchy.bigBound B R V k.S) N)
    (ready : k.Ready ψ b f ε c) (he : 0 < ε) (hε : ε ≤ 1)
    (heq : f.e = (fixedSelection i).e.scaled ε)
    (hG : 1 ≤ G) (hB : C₀+3 ≤ B) (hB₀ : 0 ≤ B)
    (ht : t ∈ Icc b.start b.stop) (e : Hierarchy.EndSigns b f V)
    (hres : b.On (fun x => ∀ α : Word, α.length ≤ 13 →
      ‖(jet α (state f) x).2.2‖ ≤ (C₀+3)*ε^2))
    (hscale : Top.μ b f t ^ (1/10 : ℝ) ≤ G*ε)
    (hS : Hierarchy.sliceSup b f N B t) :
    ∀ z ∈ Icc b.lo b.hi, ∀ α ∈ Hierarchy.lower N,
      LowerTest.weight (Top.μ b f t) α * LowerTest.projectedErrNorm f (event t z) α ≤
        p.cost G B *
          (LowerTest.major f ψ (k.ν₀/ε) N (Top.μ b f t) k.M k.H (event t z) +
            (Top.μ b f t) ^ (-(3:ℝ)/10) *
              Recovery.Product.size f N (Top.μ b f t) (event t z)) := by
  have hs := Hierarchy.full_slope ready.tube ready.bounds e ht
  exact p.at_slice ready he hε heq hG hB hB₀ ht hres hscale hS
    (fun z hz => Recovery.Product.slice_data ready.tube ht hS hs hz)

end PrefixProjectedCosts
end MHDFourCusp.Terminal.EntranceCell

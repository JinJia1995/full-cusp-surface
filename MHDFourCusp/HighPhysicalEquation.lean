import MHDFourCusp.HighPhysicalLocal
import MHDFourCusp.HighAffinePhysical
import MHDFourCusp.HighLocal

/-!
# Recovering all time letters at the physical scale

Dilating all four axes by the same number preserves the Cartesian MHD
equation. The zero and first spatial orders supplied by the comparison
give the compact range required for the time substitution.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Set Topology
open MHD MHD.PressureWord
open MHD.PressureRows (label db)
open Regional
open scoped ContDiff

variable {i : Family} {ρ L B : ℝ}

open Cusp.FromGraph
variable {z : Point} {U : Point → State}

theorem physical_equation (hu : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ U x)
    (he : ∀ᶠ x in 𝓝 z, Divergence.SolvesAt U x) (r : ℝ) (b : PressureRows.Eigen) :
    step none (physical z r U) =ᶠ[𝓝 0]
      evolution (symbols b) longitudinal ∘
        spatialJet Cartesian.e normalIndex sideIndex (physical z r U) := by
  filter_upwards [(centered_tendsto z r).eventually (hu.and he)] with y hy
  have hd := hy.1.differentiableAt (by simp)
  have h := hy.2.2
  rw [residual_split,add_assoc] at h
  have htime : step none U (z+r • y) = -(longitudinal (U (z+r • y))
      (step normalIndex U (z+r • y)) + ∑ k, transverse k (U (z+r • y))
      (step (sideIndex k) U (z+r • y))) := eq_neg_of_add_eq_zero_left h
  change step none (physical z r U) y =
    -(longitudinal (U (z+r • y)) (step normalIndex (physical z r U) y) +
      ∑ k, transverse k (U (z+r • y)) (step (sideIndex k) (physical z r U) y))
  simp only [physical_step hd,htime,smul_neg,smul_add,Finset.smul_sum,map_smul]

variable {I : Type} {n : ℕ} {δ : I → ℝ} {c : I → Sample i ρ L B}

def leftField (c : Sample i ρ L B) := physical c.z (radius c.ε) c.u.sol
def rightField (c : Sample i ρ L B) := physical c.z (radius c.ε) c.d.sol

abbrev Compared (δ : I → ℝ) (n m : ℕ) (f g : I → Point → State) :=
  Cusp.Entry.Jet Cartesian.e none (fun _ => 0) (fun _ => 0) δ (n+1) 0 (n+1) m f g

theorem all_times {d : ℝ} (hd : Metric.closedBall rest d ⊆ Ω)
    (ha : ∀ k, (c k).u.sol (c k).z ∈ Metric.closedBall rest d)
    (hp : ∀ k, (c k).d.sol (c k).z ∈ Metric.closedBall rest d)
    (hs : Compared δ n 0 (fun k => leftField (c k)) (fun k => rightField (c k))) :
    Compared δ n (n+1) (fun k => leftField (c k)) (fun k => rightField (c k)) := by
  have h₁ : normalIndex ≠ none := by simp [normalIndex]
  have h₂ : ∀ j, sideIndex j ≠ none := fun _ => by simp [sideIndex]
  obtain ⟨M,_,hM⟩ := (hs.spatial h₁ h₂).value
  let P := State × State × PressureRows.Bundle
  let K := Metric.closedBall (0 : P) M ∩ Prod.fst ⁻¹' Metric.closedBall rest d
  have hc : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (Metric.isClosed_closedBall.preimage continuous_fst)
  let b := (fixedSelection i).e
  refine physical_times_local (b := symbols b) (A := longitudinal)
    (fun k => physical_local ((anchor_smooth (c k)).mono fun _ g => g.1) _)
    (fun k => physical_local ((anchor_smooth (c k)).mono fun _ g => g.2) _) h₁ h₂
    (fun k => physical_equation ((anchor_smooth (c k)).mono fun _ g => g.1)
      (c k).close.equation _ b)
    (fun k => physical_equation ((anchor_smooth (c k)).mono fun _ g => g.2)
      (c k).plane.2 _ b) hc ?_ ?_ ?_ ?_ (by omega) hs (n+1)
  · intro k
    refine ⟨?_,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact (hM k).2.1 (by omega)
    · change leftField (c k) 0 ∈ Metric.closedBall rest d
      simpa only [leftField,physical,smul_zero,add_zero] using ha k
  · intro k
    refine ⟨?_,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact (hM k).1
    · change rightField (c k) 0 ∈ Metric.closedBall rest d
      simpa only [rightField,physical,smul_zero,add_zero] using hp k
  · exact fun _ hz => symbol_smooth 0 (hd hz.2)
  · exact fun _ hz j => symbol_smooth j.succ (hd hz.2)

end MHDFourCusp.Terminal.EntranceCell.Dilation
end

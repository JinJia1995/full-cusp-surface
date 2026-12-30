import MHDFourCusp.FormationHilbert
import MHDFourCusp.TiltedRestart27Representative

/-!
# The open ball of compatible, not necessarily localized, Cauchy data

A datum is chosen once in the graph norm of the solenoidal Sobolev
space. Its classical representative, its L² words and the complete
family of smooth approximants are fixed by that choice.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev

open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open scoped ContDiff InnerProductSpace

variable {N P : ℕ} {ε : ℝ}

theorem mem_ball_iff (X : H N) (hε : 0 < ε) (P : ℕ) :
    X ∈ Metric.ball (0 : H N) (ε^P) ↔ sizeSq N (words X.val) < ε^(2*P) := by
  rw [Metric.mem_ball,dist_zero_right,words_norm,Nat.mul_comm,pow_mul]
  exact (sq_lt_sq₀ (norm_nonneg X) (pow_pos hε P).le).symm

theorem open_ball (h : 1 ≤ N) (hε : 0 < ε) (P : ℕ) :
    IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
    ∀ v : Mode, (∃! X : H N, X ∈ Metric.ball (0 : H N) (ε^P) ∧ embed N X = v) ↔
      ∃ J : Jets, Weak N J ∧ Solenoidal J ∧ sizeSq N J < ε^(2*P) ∧ J [] = v := by
  refine ⟨Metric.isOpen_ball,Metric.mem_ball_self (pow_pos hε P),?_⟩
  intro v
  constructor
  · rintro ⟨X,⟨small,eq⟩,_⟩
    exact ⟨words X.val,X.property.1,X.property.2,(mem_ball_iff X hε P).mp small,eq⟩
  · rintro ⟨J,hw,hd,small,rfl⟩
    have eq := pack_embed h hw hd
    refine ⟨pack h hw hd,⟨?_,eq⟩,fun X hX => embed_injective _ (hX.2.trans eq.symm)⟩
    rw [mem_ball_iff _ hε,words_norm]
    exact (show ‖pack h hw hd‖^2 < ε^(2*P) by rw [pack_norm]; exact small)

theorem ball_data (hN : 3 ≤ N) (hε : 0 < ε) {X : H N}
    (hX : X ∈ Metric.ball (0 : H N) (ε^P)) :
    let J := words X.val
    let f := representative (embed N X)
    Weak N J ∧ Solenoidal J ∧ sizeSq N J < ε^(2*P) ∧
      ContDiff ℝ (↑(N-2) : WithTop ℕ∞) f ∧ GraphStep.Periods f ∧
      (∀ z, Divergence.datumDiv f z = 0) ∧ f =ᵐ[volume] lift (embed N X) ∧
      (∀ g, Continuous g → g =ᵐ[volume] lift (embed N X) → g = f) ∧
      ∀ α : List (Fin 3), α.length ≤ N-2 →
        cylinderJet α f =ᵐ[volume] lift (J α) ∧
        TendstoUniformly (fun i => cylinderJet α (regularize i (embed N X))) (cylinderJet α f)
          atTop := by
  have hw : Weak N (words X.val) := X.property.1
  exact ⟨hw,X.property.2,(mem_ball_iff X hε P).mp hX,
    hw.canonical (r := N-2) (by omega) hN X.property.2⟩

theorem ball_stable {R : ℝ} {X : H N} (hX : X ∈ Metric.ball (0 : H N) R) :
    ∃ δ > 0, ∀ Y : H N, ‖Y-X‖ < δ → Y ∈ Metric.ball (0 : H N) R := by
  obtain ⟨δ,hδ,b⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hX)
  exact ⟨δ,hδ,fun Y hY => b (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hY))⟩

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.open_ball
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.ball_data
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.ball_stable

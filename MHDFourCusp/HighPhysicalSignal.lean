import MHDFourCusp.HighPhysicalBounds

/-!
# Reference derivatives of the centered signal

For the first word we use the weighted reference jet and recover
the time entry with the equation. Starting at order two the dilation
pays both the cost of the reference derivatives and the normalization
of the signal.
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
open PressureRows (SpatialJet)

def signalRef (c : Sample i ρ L B) := signal c.z (radius c.ε) (c.J c.p) c.ε c.d.sol
def signalAct (c : Sample i ρ L B) := signal c.z (radius c.ε) (c.J c.p) c.ε c.u.sol

def firstEntry (i : Family) : Index → SpatialJet → State
  | none => evolution (PressureWord.symbols (fixedSelection i).e) longitudinal
  | some j => Fin.cases (fun p => p.2.1) (fun k p => p.2.2 k) j

theorem first_continuous (i : Family) (k : Index) :
    ContinuousAt (firstEntry i k) (fixedSelection i).axisJet := by
  cases k with
  | none =>
    exact (evolution_smooth (s := PressureWord.symbols (fixedSelection i).e)
      (p := (fixedSelection i).axisJet) (A := longitudinal)
      (symbol_smooth 0 rest_oblique.1) (fun j => symbol_smooth j.succ rest_oblique.1)).continuousAt
  | some j =>
    cases j using Fin.cases with
    | zero => exact continuous_snd.fst.continuousAt
    | succ j => exact ((continuous_apply j).comp continuous_snd.snd).continuousAt

theorem first_signal (c : Sample i ρ L B) (k : Index) :
    step k (signalRef c) 0 = firstEntry i k (c.anchor c.d.sol c.p) := by
  have hd : DifferentiableAt ℝ c.d.sol (c.z + radius c.ε • (0 : Point)) := by
    rw [smul_zero,add_zero]
    exact c.plane.1.differentiableAt (by simp)
  rw [signalRef,signal_step (show 0 < radius c.ε from pow_pos c.pos _) hd,smul_zero,add_zero,
    Sample.anchor,c.G_point]
  cases k with
  | some j => cases j using Fin.cases <;> rfl
  | none =>
    have h := c.plane.2.self_of_nhds.2
    rw [residual_split,add_assoc] at h
    have ht : step none c.d.sol c.z = -(longitudinal (c.d.sol c.z)
        (step normalIndex c.d.sol c.z) + ∑ k, transverse k (c.d.sol c.z)
        (step (sideIndex k) c.d.sol c.z)) := eq_neg_of_add_eq_zero_left h
    rw [ht]
    simp only [smul_neg,smul_add,Finset.smul_sum,← map_smul]
    rfl

theorem first_uniform (i : Family) (ρ L B : ℝ) :
    ∃ A > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ c : Sample i ρ L B,
      c.ε = ε → ∀ k : Index, ‖step k (signalRef c) 0‖ ≤ A := by
  have hv : Uniform (Sample.incoming i ρ L B)
      (fun c => fun k : Index => step k (signalRef c) 0) := by
    apply Uniform.pi
    intro k
    apply (Uniform.tendsto ((first_continuous i k).tendsto.comp Sample.tend_anchor)).congr
    exact Eventually.of_forall fun c => (first_signal c k).symm
  obtain ⟨A,hA,s,hs,h⟩ := hv
  refine ⟨A,hA,?_⟩
  filter_upwards [hs] with ε he c hc k
  exact (norm_le_pi_norm _ k).trans (h (show c.ε ∈ s by rw [hc]; exact he))

variable {n : ℕ} {M A : ℝ}

theorem high_signal (c : Sample i ρ L B) (h : RawBound n M c)
    (α : Word) (hα : α.length ≤ n+1) (h₂ : 2 ≤ α.length) :
    ‖jet α (signalRef c) 0‖ ≤ price i ρ * M := by
  have hp := c.pos
  have hj : c.J c.p ≤ price i ρ := by rw [Sample.J,c.proj]; exact c.J_bounds.2
  have hr : 0 < radius c.ε := pow_pos hp _
  have hs : (radius c.ε)^α.length ≤ (radius c.ε*c.ε) * c.ε^(102*α.length) := by
    rw [radius,← pow_mul,← pow_succ,← pow_add]
    exact pow_le_pow_of_le_one hp.le c.small (by omega)
  have hv : c.J c.p / (radius c.ε*c.ε) * (radius c.ε)^α.length ≤
      price i ρ * c.ε^(102*α.length) := by
    refine (mul_le_mul_of_nonneg_left hs (div_pos c.J_pos (mul_pos hr hp)).le).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (mul_pos hr hp).ne']
    exact mul_le_mul_of_nonneg_right hj (pow_pos hp _).le
  rw [signalRef,jet_signal c.plane.1 _ _ _ (show 0 < α.length by omega),norm_smul,
    Real.norm_eq_abs,abs_of_pos (mul_pos (div_pos c.J_pos (mul_pos hr hp)) (pow_pos hr _))]
  refine (mul_le_mul hv (h α hα) (norm_nonneg _) (mul_nonneg
    (zero_le_one.trans (price_one i ρ)) (pow_pos hp _).le)).trans_eq ?_
  rw [mul_mul_mul_comm,mul_inv_cancel₀ (pow_pos hp _).ne',mul_one]

theorem reference_signal (c : Sample i ρ L B) (hA : 0 ≤ A)
    (h : RawBound n M c) (h₁ : ∀ k : Index, ‖step k (signalRef c) 0‖ ≤ A)
    (α : Word) (hα : α.length ≤ n+1) :
    ‖jet α (signalRef c) 0‖ ≤ max A (price i ρ * M) := by
  rcases α with _ | ⟨k,_ | ⟨j,β⟩⟩
  · have hz : signalRef c 0 = 0 := by simp [signalRef,signal,physical]
    change ‖signalRef c 0‖ ≤ _
    rw [hz,norm_zero]
    exact hA.trans (le_max_left _ _)
  · exact (h₁ k).trans (le_max_left _ _)
  · exact (high_signal c h _ hα (by simp)).trans (le_max_right _ _)

end MHDFourCusp.Terminal.EntranceCell.Dilation
end

import MHDFourCusp.RegularEnergy
import MHDFourCusp.GraphJetChain

/-!
# One physical time derivative of a spatial word

The energy comparison is already complete. We can therefore use
a polynomial bound for every coefficient in this recovery step,
including the first spatial derivative of the background.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open PressureWord (step)
open scoped ContDiff

variable {N k P : ℕ} {ε B G L A M D : ℝ} {U V W : Field} {x : Point} {K : Set State}

def timeLoss (N P : ℕ) := P*(N+1)+50

theorem envelope_bound (he : 0 < ε) (hs : ε ≤ 1) (hb : 0 < B) (τ : Family → ℝ) (t : ℝ)
    (N P : ℕ) : majorant ε B τ t ≤
      (B*(1+Fintype.card Family)) * (ε^(timeLoss N P))⁻¹ := by
  have h : 1 ≤ (ε^(timeLoss N P))⁻¹ := one_le_inv₀ (pow_pos he _) |>.mpr (pow_le_one₀ he.le hs)
  have h' : (ε^50)⁻¹ ≤ (ε^(timeLoss N P))⁻¹ :=
    (inv_le_inv₀ (pow_pos he _) (pow_pos he _)).mpr
      (pow_le_pow_of_le_one he.le hs (Nat.le_add_left _ _))
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (kernel_cap he (τ i) t).trans h'
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h₁
  rw [majorant,mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hs.trans h) h₁) hb.le

theorem raw_top (hk : k ≤ N) (W : Field) (x : Point) :
    topSize k W x ≤ lengthSum (raw N W) x := by
  let i : Fin (N+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  rw [lengthSum,Fintype.sum_sigma]
  exact Finset.single_le_sum
    (f := fun j : Fin (N+1) => ∑ α : Word j.val, ‖raw N W ⟨j,α⟩ x‖)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)

theorem raw_low (hk : k ≤ N) (W : Field) (x : Point) :
    lowSize k W x ≤ N * lengthSum (raw N W) x := by
  unfold lowSize
  have h := Finset.sum_le_sum (s := Finset.range k) fun i hi =>
    raw_top (((Finset.mem_range.mp hi).le.trans hk)) W x
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (lengthSum_nonneg _ _))

theorem raw_one (hk : k ≤ N) (α : Word k) (W : Field) (x : Point) :
    ‖spaceJet α W x‖ ≤ lengthSum (raw N W) x := (le_topSize α W x).trans (raw_top hk W x)

theorem advective (h : Coefficients K M) (hu : U x ∈ K)
    (hk : k+1 ≤ N) (α : Word k) (W : Field) :
    ‖step none (spaceJet α W) x‖ ≤ ‖forcing U (spaceJet α W) x‖ +
      3*M*lengthSum (raw N W) x := by
  let F (i : Fin 3) := symbol i (U x) (Divergence.spatial (spaceJet α W) x i)
  have hi (i : Fin 3) : ‖F i‖ ≤ M * lengthSum (raw N W) x := by
    apply ((symbol i (U x)).le_opNorm _).trans
    refine mul_le_mul (h.symbolNorm i _ hu) ?_ (norm_nonneg _) h.nonneg
    change ‖step (some i) (spaceJet α W) x‖ ≤ _
    rw [step_spaceJet]
    exact raw_one hk _ W _
  have he := (norm_sum_le (Finset.univ : Finset (Fin 3)) F).trans
    (Finset.sum_le_sum (fun i _ => hi i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_assoc] at he
  have eq : step none (spaceJet α W) x = forcing U (spaceJet α W) x - ∑ i, F i :=
    (add_sub_cancel_right _ _).symm
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl he)

def slopeCost (N : ℕ) (A M D : ℝ) :=
  3*M*D + A*D + A*N + 3*M

theorem time_bound (hc : Coefficients K M) (hv : Convex ℝ K) (ht : Tame K N P L A)
    (ha : 0 < A) (hd : 0 < D) (hi : JetInput K k P L U V x ε G)
    (hg : G ≤ D * (ε^(timeLoss N P))⁻¹)
    (hk : k+1 ≤ N) (α : Word k) :
    ‖step none (spaceJet α (U-V)) x‖ ≤ slopeCost N A M D * (ε^(timeLoss N P))⁻¹ *
      lengthSum (raw N (U-V)) x := by
  let S := lengthSum (raw N (U-V)) x
  let J := (ε^(timeLoss N P))⁻¹
  have hs : 0 ≤ S := lengthSum_nonneg _ _
  have he := hi.pos
  have hj : 1 ≤ J := (one_le_inv₀ (pow_pos he _)).mpr (pow_le_one₀ he.le hi.small)
  have hp : 0 ≤ M := hc.nonneg
  have hn : 0 ≤ J := zero_le_one.trans hj
  have h₀ : 3*M*S ≤ 3*M*J*S := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) hj) hs
  refine (advective hc hi.uK hk α (U-V)).trans (le_trans (add_le_add le_rfl h₀) ?_)
  have h₁ : 0 ≤ 3*M*D*J*S := by positivity
  have h₂ : 0 ≤ A*D*J*S := by positivity
  have h₃ : 0 ≤ A*N*J*S := by positivity
  unfold slopeCost
  change ‖forcing U (spaceJet α (U-V)) x‖ + 3*M*J*S ≤ (3*M*D + A*D + A*N + 3*M)*J*S
  cases k with
  | zero =>
    rw [spaceJet_zero]
    have hz := hc.forcing_bound hv hi.uK hi.vK (hi.us.differentiableAt (by simp))
      (hi.vs.differentiableAt (by simp)) hi.eqU.self_of_nhds hi.eqV.self_of_nhds hi.gradV
    have hw := raw_one (show 0 ≤ N from Nat.zero_le _) α (U-V) x
    rw [spaceJet_zero] at hw
    have hb : 3*(M*‖(U-V) x‖*G) ≤ 3*(M*S*(D*J)) := by
      have hgn := hi.gnonneg
      change ‖(U-V) x‖ ≤ S at hw
      change G ≤ D * J at hg
      gcongr
    linarith only [hz,hb,h₂,h₃]
  | succ k =>
    have hkn := (Nat.le_of_succ_le hk)
    have hb := ht (Nat.succ_pos _) hkn hi α
    have ht' : A*G*topSize (k+1) (U-V) x ≤ A*(D*J)*S :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg ha.le) (raw_top hkn _ _)
        (topSize_nonneg _ _ _) (by positivity)
    have hi' : (ε^(P*(k+1+1)))⁻¹ ≤ J := by
      apply (inv_le_inv₀ (pow_pos he _) (pow_pos he _)).mpr
      apply pow_le_pow_of_le_one he.le hi.small
      exact (Nat.mul_le_mul_left P (Nat.succ_le_succ hkn)).trans (Nat.le_add_right _ _)
    have hl : A*(ε^(P*(k+1+1)))⁻¹*lowSize (k+1) (U-V) x ≤ A*J*(N*S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hi' ha.le) (raw_low hkn _ _)
        (lowSize_nonneg _ _ _) (by positivity)
    have hfinal := hb.trans (add_le_add ht' hl)
    linarith only [hfinal,h₁]

end MHDFourCusp.MHD.CartesianEnergy
end

import MHDFourCusp.SumTrace
import MHDFourCusp.DifferenceTame

/-!
# Separating the diagonal and triangular terms

The current for order k uses the column ε^(q*k) D^k w. We choose
q so large that every lower order coefficient carries at least one
positive power of ε after the change of scale.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open Divergence (Field SolvesAt)
open scoped ContDiff

abbrev Orders (N : ℕ) := (k : Fin (N+1)) × Word k.val

def raw (N : ℕ) (W : Field) : Orders N → Field := fun a => spaceJet a.2 W
def scaled (N q : ℕ) (ε : ℝ) (W : Field) : Orders N → Field :=
  fun a => (ε^(q*a.1.val)) • raw N W a

def exponent (N P : ℕ) := P*(N+1)+1

variable {N P k q : ℕ} {ε G L c A C : ℝ} {K : Set State}
  {U V W : Field} {x : Point}

theorem scaled_norm (he : 0 < ε) (q : ℕ) (W : Field) (x : Point) (a : Orders N) :
    ‖scaled N q ε W a x‖ = ε^(q*a.1.val) * ‖raw N W a x‖ := by
  rw [scaled,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos he _)]

theorem scaled_below (he : 0 < ε) (hs : ε ≤ 1) (N q : ℕ) (W : Field) (x : Point) :
    ε^(q*N*2) * squareSum (raw N W) x ≤ squareSum (scaled N q ε W) x := by
  rw [squareSum,squareSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [scaled_norm he,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one he.le hs
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left q (Nat.le_of_lt_succ a.1.isLt)))) (sq_nonneg _)

theorem scaled_above (he : 0 < ε) (hs : ε ≤ 1) (N q : ℕ) (W : Field) (x : Point) :
    squareSum (scaled N q ε W) x ≤ squareSum (raw N W) x := by
  refine Finset.sum_le_sum fun a _ => ?_
  rw [scaled_norm he,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pow_pos he _).le (pow_le_one₀ he.le hs))

theorem weighted_top (he : 0 < ε) (hk : k ≤ N) (q : ℕ) (W : Field) (x : Point) :
    ε^(q*k) * topSize k W x ≤ lengthSum (scaled N q ε W) x := by
  let i : Fin (N+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  rw [lengthSum,Fintype.sum_sigma]
  apply le_trans _ (Finset.single_le_sum
    (f := fun j : Fin (N+1) => ∑ α : Word j.val, ‖scaled N q ε W ⟨j,α⟩ x‖)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i))
  rw [topSize,Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun α _ => (scaled_norm he q W x ⟨i,α⟩).symm)

theorem power_shift {l : ℕ} (he : 0 < ε) (hs : ε ≤ 1) (hl : l < k)
    (hk : k ≤ N) (P : ℕ) :
    ε^(exponent N P*k) * (ε^(P*(k+1)))⁻¹ ≤ ε * ε^(exponent N P*l) := by
  rw [← div_eq_mul_inv,div_le_iff₀ (pow_pos he _),← pow_succ',← pow_add]
  apply pow_le_pow_of_le_one he.le hs
  have h₁ := Nat.mul_le_mul_left (exponent N P) (show l+1 ≤ k from hl)
  rw [Nat.mul_add,Nat.mul_one] at h₁
  have h₂ : P*(k+1) ≤ P*(N+1) := Nat.mul_le_mul_left P (Nat.succ_le_succ hk)
  unfold exponent at *
  omega

theorem weighted_low (he : 0 < ε) (hs : ε ≤ 1)
    (hk : k ≤ N) (P : ℕ) (W : Field) (x : Point) :
    ε^(exponent N P*k) * (ε^(P*(k+1)))⁻¹ * lowSize k W x ≤
      N * (ε * lengthSum (scaled N (exponent N P) ε W) x) := by
  let M := lengthSum (scaled N (exponent N P) ε W) x
  have hh (l : ℕ) (hl : l ∈ Finset.range k) :
      ε^(exponent N P*k)*(ε^(P*(k+1)))⁻¹ * topSize l W x ≤ ε * M := by
    have h := Finset.mem_range.mp hl
    apply le_trans (mul_le_mul_of_nonneg_right (power_shift he hs h hk P)
      (topSize_nonneg l W x))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_top he (h.le.trans hk) _ _ _) he.le
  rw [lowSize,Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum hh)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
    (mul_nonneg he.le (lengthSum_nonneg _ _))

theorem forcing_scale (c : ℝ) (U : Field) (h : DifferentiableAt ℝ W x) :
    forcing U (c • W) x = c • forcing U W x := by
  unfold forcing residual Divergence.spatial
  change fderiv ℝ (fun y => c • W y) x _ + _ = _
  have he : fderiv ℝ (c • W) x = c • fderiv ℝ W x :=
    (h.hasFDerivAt.const_smul c).fderiv
  rw [fderiv_const_smul h]
  simp only [he,ContinuousLinearMap.smul_apply,map_smul,smul_add,Finset.smul_sum]

theorem weighted_forcing (h : JetInput K k P L U V x ε G) (hg : ε ≤ G)
    (hk : k ≤ N) (a : Word k) (ha : 0 < A)
    (hf : ‖forcing U (spaceJet a (U-V)) x‖ ≤ A*G*topSize k (U-V) x +
        A*(ε^(P*(k+1)))⁻¹*lowSize k (U-V) x) :
    ‖forcing U (scaled N (exponent N P) ε (U-V) ⟨⟨k,Nat.lt_succ_of_le hk⟩,a⟩) x‖ ≤
      A*(1+N)*G*lengthSum (scaled N (exponent N P) ε (U-V)) x := by
  let M := lengthSum (scaled N (exponent N P) ε (U-V)) x
  let d := ε^(exponent N P*k)
  have he := h.pos
  have hm : 0 ≤ M := lengthSum_nonneg _ _
  have hh : ContDiffAt ℝ ∞ (spaceJet a (U-V)) x := spaceJet_smooth a (h.us.sub h.vs)
  change ‖forcing U (d • spaceJet a (U-V)) x‖ ≤ A*(1+N)*G*M
  have hd : 0 < d := pow_pos he _
  rw [forcing_scale _ U (hh.differentiableAt (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos hd]
  apply le_trans (mul_le_mul_of_nonneg_left hf hd.le)
  have h₁ : d * topSize k (U-V) x ≤ M := weighted_top he hk _ _ _
  have h₂ : d * (ε^(P*(k+1)))⁻¹ * lowSize k (U-V) x ≤ N * (G*M) :=
    (weighted_low he h.small hk P _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hg hm) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg ha.le h.gnonneg),
    mul_le_mul_of_nonneg_left h₂ ha.le]

end MHDFourCusp.MHD.CartesianEnergy
end

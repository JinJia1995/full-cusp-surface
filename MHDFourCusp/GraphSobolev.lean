import MHDFourCusp.JetTime
import MHDFourCusp.MixedSobolev

/-!
# Pointwise control using only the first derivative of the height

Apply the two transverse derivatives before the longitudinal one.
Each resulting term contains either one more spatial derivative,
or a single time derivative multiplied by a bounded slope.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open Divergence (Field)
open PressureWord (step)
open scoped ContDiff

variable {N k : ℕ} {K d θ : ℝ} {W : Field} {x : Point} {R : ℝ → ℝ}

theorem raw_square (hk : k ≤ N) (α : Word k) (W : Field) (x : Point) :
    ‖spaceJet α W x‖^2 ≤ squareSum (raw N W) x :=
  le_squareSum (raw N W) x ⟨⟨k,Nat.lt_succ_of_le hk⟩,α⟩

theorem length_square {ι : Type} [Fintype ι] (Y : ι → Field) (x : Point) :
    (lengthSum Y x)^2 ≤ (Fintype.card ι : ℝ)^2 * squareSum Y x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => pair_le Y x i
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [sq,sq,mul_assoc (Fintype.card ι : ℝ)]
  exact h

def TimeControl (N : ℕ) (D : ℝ) (W : Field) (x : Point) :=
  ∀ j, j+1 ≤ N → ∀ γ : Word j,
    ‖step none (spaceJet γ W) x‖ ≤ D * lengthSum (raw N W) x

def traceCost (N : ℕ) (K : ℝ) := 2 + (K * Fintype.card (Orders N))^2

theorem TimeControl.squared (h : TimeControl N K W x) {j : ℕ} (hj : j+1 ≤ N)
    (γ : Word j) : ‖step none (spaceJet γ W) x‖^2 ≤
      (K * Fintype.card (Orders N))^2 * squareSum (raw N W) x := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (h j hj γ) 2).trans ?_
  rw [mul_pow,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (length_square _ _) (sq_nonneg _)

theorem mixed_bound (hR : ContDiff ℝ ∞ R) (hs : θ ∈ Icc (0:ℝ) 1)
    (hx : ∀ x, |deriv R x| ≤ 1/2)
    (hw : ∀ z, ContDiffAt ℝ ∞ W (push R (event θ z)))
    (ht : ∀ z ∈ cylinder, TimeControl N K W (push R (event θ z)))
    (hk : k+3 ≤ N) (α : Word k) {l : List (Fin 3)} (hl : l.length ≤ 2)
    (h₀ : 0 ∉ l) {β : List (Fin 3)} (hb : β ∈ [l,l++[0]]) {z : Space} (hz : z ∈ cylinder) :
    ‖cylinderJet β (restrictGraph R θ (spaceJet α W)) z‖^2 ≤
      traceCost N K * squares R θ (raw N W) z := by
  obtain ⟨γ,ξ,hg,he⟩ := cylinderJet_spaceJet_bound hR hs hx hw α h₀
  have hg' := (ht z hz).squared (by omega : k+l.length+1 ≤ N) γ
  unfold traceCost squares
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h
  · rw [h,hg]
    exact (raw_square (by omega : k+l.length ≤ N) γ W _).trans
      (le_mul_of_one_le_left (squareSum_nonneg _ _) (by nlinarith [sq_nonneg (K * (Fintype.card (Orders N) : ℝ))]))
  · rw [h]
    refine (he z).trans ?_
    have hξ := raw_square (by omega : k+l.length+1 ≤ N) ξ W (push R (event θ z))
    linarith only [hξ,hg',sq_nonneg (‖step none (spaceJet γ W) (push R (event θ z))‖)]

theorem jet_cont {f : Space → State} (hf : ContDiff ℝ ∞ f) (β : List (Fin 3)) :
    ContDiff ℝ ∞ (cylinderJet β f) := by
  induction β generalizing f with
  | nil => exact hf
  | cons i l ih =>
    rw [cylinderJet,Chain.mixed_cons]
    exact ih ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

theorem on_graph (hR : ContDiff ℝ ∞ R) (hs : θ ∈ Icc (0:ℝ) 1)
    (hx : ∀ x, |deriv R x| ≤ 1/2)
    (hw : ∀ z, ContDiffAt ℝ ∞ W (push R (event θ z)))
    (ht : ∀ z ∈ cylinder, TimeControl N K W (push R (event θ z)))
    (hi : IntegrableOn (squares R θ (raw N W)) cylinder) (hk : k+3 ≤ N) (α : Word k)
    {z : Space} (hz : z ∈ cylinder) :
    ‖spaceJet α W (push R (event θ z))‖^2 ≤
      64 * (traceCost N K * energy R θ (raw N W)) := by
  have hf := restrictGraph_spaceJet_smooth hR hw α
  refine mixed_sobolev_eight (hf.of_le (by decide)) ?_ z hz
  intro l hl β hb
  have h₁ : l.length ≤ 2 ∧ 0 ∉ l := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> decide
  have hc := (((jet_cont hf β).continuous.norm).pow 2).continuousOn (s := cylinder)
  have hg : IntegrableOn (fun y => traceCost N K * squares R θ (raw N W) y) cylinder :=
    Integrable.const_mul hi _
  have h₂ := squeeze hc (fun _ _ => sq_nonneg _) hg (fun _ hy =>
    mixed_bound hR hs hx hw ht hk α h₁.1 h₁.2 hb hy)
  rwa [integral_const_mul] at h₂

end MHDFourCusp.MHD.CartesianEnergy
end

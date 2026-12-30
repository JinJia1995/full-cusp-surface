import MHDFourCusp.RegularDifference

/-!
# A finite collection of physical currents

We apply the estimate to all ordered spatial derivatives of the
difference. Each source may be bounded by the sum of the sizes
of all columns.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {ι : Type} [Fintype ι] {F : ι → Flux} {x : Point} {U : Field}
  {Y : ι → Field} {K : Set State} {C c G A : ℝ}

def addFlux (F : ι → Flux) : Flux := fun j x => ∑ i, F i j x

theorem addFlux_smooth (hf : ∀ i j, ContDiffAt ℝ 1 (F i j) x) (j) :
    ContDiffAt ℝ 1 (addFlux F j) x :=
  ContDiffAt.sum (fun i _ => hf i j)

theorem addFlux_diagonal (hf : ∀ i j, ContDiffAt ℝ 1 (F i j) x) (j) :
    diagonal (addFlux F) j x = ∑ i, diagonal (F i) j x := by
  unfold PressureEnergy.diagonal addFlux
  rw [fderiv_sum (fun i _ => (hf i j).differentiableAt (by decide)),ContinuousLinearMap.sum_apply]

theorem addFlux_div (hf : ∀ i j, ContDiffAt ℝ 1 (F i j) x) :
    totalDiv (addFlux F) x = ∑ i, totalDiv (F i) x := by
  simp only [totalDiv,spaceDiv,addFlux_diagonal hf,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]

theorem addFlux_speed (hs : ∀ i, |F i .a x| ≤ 7/4 * F i .t x) :
    |addFlux F .a x| ≤ 7/4 * addFlux F .t x := by
  rw [addFlux,addFlux,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hs i))

def totalCurrent (U : Field) (Y : ι → Field) := addFlux (fun i => current U (Y i))
def lengthSum (Y : ι → Field) (x : Point) := ∑ i, ‖Y i x‖
def squareSum (Y : ι → Field) (x : Point) := ∑ i, ‖Y i x‖^2

theorem lengthSum_nonneg (Y : ι → Field) (x : Point) : 0 ≤ lengthSum Y x :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem squareSum_nonneg (Y : ι → Field) (x : Point) : 0 ≤ squareSum Y x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem le_squareSum (Y : ι → Field) (x : Point) (i : ι) :
    ‖Y i x‖^2 ≤ squareSum Y x :=
  Finset.single_le_sum (f := fun j => ‖Y j x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem pair_le (Y : ι → Field) (x : Point) (i : ι) :
    lengthSum Y x * ‖Y i x‖ ≤ Fintype.card ι * squareSum Y x := by
  rw [lengthSum,Finset.sum_mul]
  have h (j : ι) : ‖Y j x‖ * ‖Y i x‖ ≤ squareSum Y x := by
    nlinarith only [le_squareSum Y x i,le_squareSum Y x j,sq_nonneg (‖Y j x‖-‖Y i x‖)]
  exact (Finset.sum_le_sum (fun j _ => h j)).trans_eq (by simp)

def sumCost (ι : Type) [Fintype ι] (c C A : ℝ) :=
  C + Fintype.card ι * (C * A * (Fintype.card ι / c))

theorem sumCost_pos (ι : Type) [Fintype ι] (hc : 0 < c) (hC : 0 < C) (ha : 0 < A) :
    0 < sumCost ι c C A := by unfold sumCost; positivity

def Controlled (U : Field) (Y : ι → Field) (x : Point) (C G A : ℝ) :=
  ∀ i, totalDiv (current U (Y i)) x ≤ C * G * current U (Y i) .t x +
    C * (A * G * lengthSum Y x) * ‖Y i x‖

namespace CurrentBounds
variable (a : CurrentBounds K c C)
include a

theorem sum_lower (hu : U x ∈ K) (Y : ι → Field) :
    c * squareSum Y x ≤ totalCurrent U Y .t x := by
  rw [squareSum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => a.lower hu (Y i)

theorem sum_upper (hu : U x ∈ K) (Y : ι → Field) :
    totalCurrent U Y .t x ≤ C * squareSum Y x := by
  rw [squareSum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => a.upper hu (Y i)

theorem sum_div (hu : U x ∈ K) (hs : ContDiffAt ℝ 1 U x)
    (hy : ∀ i, ContDiffAt ℝ 1 (Y i) x) (hg : 0 ≤ G) (ha : 0 < A)
    (h : Controlled U Y x C G A) :
    totalDiv (totalCurrent U Y) x ≤ sumCost ι c C A * G * totalCurrent U Y .t x := by
  let T := totalCurrent U Y .t x
  let N : ℝ := Fintype.card ι
  have low : squareSum Y x ≤ T / c := (le_div_iff₀' a.lower_pos).mpr (a.sum_lower hu Y)
  have h₁ (i : ι) :
      totalDiv (current U (Y i)) x ≤ C*G*current U (Y i) .t x + C*A*G*(N*(T/c)) := by
    have h₂ := (pair_le Y x i).trans (mul_le_mul_of_nonneg_left low (by positivity))
    have := a.upper_pos
    refine (h i).trans (add_le_add le_rfl ?_)
    rw [show C * (A*G*lengthSum Y x) * ‖Y i x‖ =
      C*A*G*(lengthSum Y x * ‖Y i x‖) by ring]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have h₃ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at h₃
  rw [totalCurrent,addFlux_div (fun i => current_smooth (a.positive hu) hs (hy i))]
  apply le_trans h₃
  change C*G*T + N*(C*A*G*(N*(T/c))) ≤ (C + N * (C*A*(N/c))) * G * T
  exact le_of_eq (by ring)

end CurrentBounds
end MHDFourCusp.MHD.CartesianEnergy
end

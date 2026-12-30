import MHDFourCusp.OrderWeights
import MHDFourCusp.HigherReference

/-!
# The full physical current through any finite order

The zeroth column uses the difference equation directly. The other
columns use the exact commuted equation and its scaled source bound.
All orders share one logarithmic coefficient.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {N P k : ℕ} {ε G L c A C : ℝ} {K : Set State}
  {U V W : Field} {x : Point}

def Tame (K : Set State) (N P : ℕ) (L A : ℝ) :=
  ∀ {k : ℕ}, 1 ≤ k → k ≤ N → ∀ {U V x ε G}, JetInput K k P L U V x ε G →
    ∀ α : Word k, ‖forcing U (spaceJet α (U-V)) x‖ ≤ A*G*topSize k (U-V) x +
      A*(ε^(P*(k+1)))⁻¹*lowSize k (U-V) x

theorem tame (hK : IsCompact K) (hc : Convex ℝ K) (ho : K ⊆ Ω)
    (N P : ℕ) (hL : 0 ≤ L) : ∃ A > (0:ℝ), Tame K N P L A := by
  choose C hp h using fun j : Fin (N+1) =>
    forcing_tame hK hc ho (by omega : 1 ≤ j.val+1) P hL
  let A := ∑ j, C j
  have le (j) : C j ≤ A :=
    Finset.single_le_sum (f := C) (fun i _ => (hp i).le) (Finset.mem_univ j)
  refine ⟨A,(hp 0).trans_le (le 0),?_⟩
  intro k hk hk' U V x ε G g α
  cases k with
  | zero => omega
  | succ k =>
    let j : Fin (N+1) := ⟨k,by omega⟩
    have he := g.pos
    have hg := g.gnonneg
    refine (h j g α).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le j) hg)
        (topSize_nonneg _ _ _)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le j) (by positivity)) (lowSize_nonneg _ _ _)

theorem zeroth {j : Fin (N+1)} (hj : j.val = 0) (α : Word j.val) (q : ℕ)
    (ε : ℝ) (W : Field) : scaled N q ε W ⟨j,α⟩ = W := by
  cases j with
  | mk k hk =>
    change k = 0 at hj
    subst k
    change (ε^(q*0)) • spaceJet α W = W
    rw [spaceJet_zero,Nat.mul_zero,pow_zero,one_smul]

theorem controlled (h : CurrentBounds K c C) (ht : Tame K N P L A) (ha : 0 < A)
    (hi : ∀ j, j ≤ N → JetInput K j P L U V x ε G) (hg : ε ≤ G) :
    Controlled U (scaled N (exponent N P) ε (U-V)) x C G (A*(1+N)) := by
  rintro ⟨k,α⟩
  have hk := Nat.le_of_lt_succ k.isLt
  have g := hi _ hk
  have hs := g.us.differentiableAt (by simp)
  have h₁ := g.eqU.self_of_nhds
  have h₂ := h.upper_pos
  have h₃ := g.gnonneg
  rcases Nat.eq_zero_or_pos k.val with hk₀|hp
  · rw [zeroth hk₀]
    apply le_trans (h.difference g.uK g.vK hs (g.vs.differentiableAt (by simp))
      h₁ g.eqV.self_of_nhds h₃ g.gradU g.gradV)
    apply le_add_of_nonneg_right
    exact mul_nonneg (mul_nonneg h₂.le
      (mul_nonneg (by positivity) (lengthSum_nonneg _ _))) (norm_nonneg _)
  · have hw := weighted_forcing g hg hk α ha (ht hp hk g α)
    have hd : ContDiffAt ℝ ∞ (spaceJet α (U-V)) x := spaceJet_smooth α (g.us.sub g.vs)
    have he : DifferentiableAt ℝ (scaled N (exponent N P) ε (U-V) ⟨k,α⟩) x :=
      (hd.differentiableAt (by simp)).const_smul (ε^(exponent N P*k.val))
    refine (le_abs_self _).trans ((h.forced g.uK hs he h₁ h₃ g.gradU).trans ?_)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw h₂.le) (norm_nonneg _))

open Regional RegularCost

variable {R T : ℝ → ℝ} {θ B m : ℝ} {n : ℕ}
  {τ a : Family → ℝ} {w : PlaneRays.Profile}

def planePower (N : ℕ) := 102*(N+1)
def losses (N : ℕ) := exponent N (planePower N)

theorem assemble {r : ℝ} (hb : CurrentBounds (Metric.closedBall rest r) c C)
    (ht : Tame (Metric.closedBall rest r) N (planePower N) L A)
    (ha : 0 < A) (he : 0 < ε) (he' : ε ≤ 1) (hl : ε^2+L*ε ≤ r) (hB : 0 < B)
    (g : Reference N ε B m L n T w τ a)
    (h : Regular T w ε) (hr : Interior ε T R) (b : Higher N ε R θ U (planeLift w)) :
    Collection (Metric.closedBall rest r) R (majorant ε (B+1) τ) θ C (A*(1+N))
      (ε^(losses N*N*2)) U (raw N (U-planeLift w)) (scaled N (losses N) ε (U-planeLift w)) := by
  have d := nearby he he' hl g h hr b.toBootstrap
  have smooth (s) (hs : s ∈ Icc 0 θ) (y) (hy : y ∈ cylinder) :
      ContDiffAt ℝ ∞ (U-planeLift w) (push R (event s y)) :=
    (b.regular s hs y hy).sub (ref_smooth he h hr b.time s hs y hy)
  refine ⟨b.time,hr.toRegion,majorant_continuous he _ _,
    fun t => (majorant_pos he (by positivity) τ t).le,d.perturbed,?_,?_,?_,
    by positivity,by positivity,scaled_below he he' _ _ _,scaled_above he he' _ _ _,?_⟩
  · exact fun i t h₁ y h₂ => (spaceJet_smooth i.2 (smooth t h₁ y h₂)).of_le (by decide)
  · intro i t h₁ y h₂
    have hh := (spaceJet_smooth i.2 (smooth t h₁ y h₂)).of_le
      (show (1:WithTop ℕ∞) ≤ ∞ by decide)
    exact contDiffAt_const.smul hh
  · intro i j z
    exact congrArg (fun v : State => (ε^(losses N*i.1.val)) • v)
      (((b.periods.sub (plane_periodic w)).spaceJet i.2) j z)
  · intro t h₁ y h₂
    apply controlled hb ht ha (fun k hk => higher_input he he' hl g h hr b hk t h₁ y h₂)
    exact le_trans (le_mul_of_one_le_left he.le (by linarith only [hB] : 1 ≤ B + 1))
      (majorant_base he (by positivity) τ _)

end MHDFourCusp.MHD.CartesianEnergy
end

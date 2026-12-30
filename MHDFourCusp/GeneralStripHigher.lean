import MHDFourCusp.FormationHigher
import MHDFourCusp.GeneralStripLayers

/-!
# Arbitrary finite order recovery before projecting to the physical theorem
-/
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X)
open PressureEnergy (Point Space)
open PressureRows (Chart)
open PressureWord (Q)
open PressureWord.Top.Joint.Cut (HighField)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil)
open PressureWord.Top.Joint.Fiber.Roof (attach below)
open scoped ContDiff

variable {P₀ : Problem 2 State}
variable {e₀ : PressureRows.Eigen} {U₀ : State} {d₀ : ℝ}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

open PressureWord.Top.Joint.Fiber (BranchBounds)
def BranchOrder (e₀ : PressureRows.Eigen) (U₀ : State) (d₀ : ℝ) (n : ℕ) (u : Development P₀) (i : Family) (b : Budget)
    (k M ε A H K l H' V t₀ : ℝ) (T Y : Angles → ℝ) : Prop :=
  ∃ (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q) (L : Angles → ℝ),
    BranchIncomingAt e₀ U₀ d₀ u i b k M ε A H K l H' V t₀ T Y Φ F G L ∧ Improved n ε T Y L Φ F

theorem higher_limit_at (b : Budget) (i : Family) (M : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ → ∀ {d₀ : ℝ}, ∀ D ≥ (0:ℝ),
    ∀ {P : Problem 2 State} {v : Development P}
      {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {k A H K L₀ H' V t₀ τ : ℝ} {T X₀ : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < k → 0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi)) →
      (∀ j z, let t := (h j).trial z
        HighField (l j) (u j) t.q t.F ε t.T (n+7) D) →
      (∀ j z m, m ≤ 11 → ‖iteratedFDeriv ℝ m (fun y => t₀+S j y-τ) z‖ ≤ ε^16) →
      (∀ j, ContDiff ℝ 11 (fun z => t₀+S j z)) →
      (∀ z, t₀+ε^50/2 ≤ T z) →
      (∀ z, Tendsto (fun j => t₀+S j z) along (𝓝 (T z))) →
      ContDiff ℝ 10 T →
      (∃ Φ F L, BranchIncomingAt e₀ U₀ d₀ v i b k M ε A H K L₀ H' V t₀ T X₀ Φ F
        (value (fun j => attach (S j) (fderiv ℝ (h j).field))) L) →
      BranchOrder e₀ U₀ d₀ n v i b k M ε A H K L₀ H' V t₀ T X₀ := by
  have tiny : ∀ᶠ ε : ℝ in 𝓝 0, ε^6 < b.Δ :=
    (show ContinuousAt (fun e : ℝ => e^6) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using b.hΔ)
  filter_upwards [b.high_field i (n+4),Ioo_mem_nhdsGT zero_lt_one,regular_row_at M (H := H₀) hR₀,
    tiny.filter_mono nhdsWithin_le_nhds] with ε cost he rowOK fee e₀ U₀ branch d₀
  intro D hD P v ξ d q l u ρ κ S Y k A H K L₀ H' V t₀ τ T X₀ h hk start cell bound
    price reg time clocks st contact
  obtain ⟨Φ,F,L,hit⟩ := contact
  obtain ⟨B,hB,get⟩ := cost D hD
  have speed := time_derivative (S := S) ⟨he.1,he.2.le⟩ reg price clocks
  have smooth (j : ℕ) : ContDiff ℝ 11 (S j) := by
    simpa only [add_sub_cancel_left] using (reg j).sub (contDiff_const (c := t₀))
  refine ⟨Φ,F,_,L,hit,?_⟩
  refine (BranchIncomingAt.layers (f := fun j => (h j).field) hit hn he hk (rowOK branch)
    (st.of_le (by decide)) hB smooth price (fun z => (speed z).1) rfl ?_).1
  have late : t₀+ε^50/4 < T 0 :=
    lt_of_lt_of_le (by linarith only [pow_pos he.1 50]) (time 0)
  filter_upwards [(clocks 0).eventually (lt_mem_nhds late)] with j hj
  change t₀+ε^50/4 < t₀+S j 0 at hj
  have duration (z) : ε^50/16 < S j z := by linarith only [hj,(h j).floor z]
  obtain ⟨rad,left,right,lo,up⟩ := cell j
  have read := get (h j) start rad left right lo up (fun z => (duration z).le) (bound j)
  have side : ε^8 ≤ b.Δ*ε^2 :=
    (show ε^8 = ε^6*ε^2 by ring).trans_le
      (mul_le_mul_of_nonneg_right fee.le (sq_nonneg _))
  let t := (h j).trial 0
  have sub : below (S j) (-(ε^8)) (ε^8) ⊆ below (S j) (l j 0) (u j 0) :=
    fun _ hy => ⟨hy.1,hy.2.1,t.left.trans_lt ((neg_le_neg side).trans_lt hy.2.2.1),
      hy.2.2.2.trans_le (side.trans t.right)⟩
  exact ⟨duration,fun y hy => (read y (sub hy)).1,fun y hy => (read y (sub hy)).2⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.higher_limit_at

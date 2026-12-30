import MHDFourCusp.RestartTimePaste
import Mathlib.Topology.Order.IsLUB

/-! Pasting progressively longer charts gives a sequence of graph
functions which is pointwise constant on every earlier time slab.
Its stabilized function has the same germ as each chart strictly
before the corresponding cut, including at lateral boundary labels. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Set Filter Topology
open MHD.PressureEnergy (Box)
open scoped Topology

noncomputable def stablePosition (σ : ℕ → ℝ) (φ : ℕ → Cartesian.Space 2 → ℝ) (f : Cartesian.Space 2 → ℝ)
    (p : Cartesian.Space 2) : ℝ := by
  classical exact if h : ∃ n, Cartesian.time 2 p ≤ σ n then φ (Nat.find h) p else f p

theorem stablePosition_at {σ : ℕ → ℝ} {φ : ℕ → Cartesian.Space 2 → ℝ} {f : Cartesian.Space 2 → ℝ}
    (hσ : Monotone σ)
    (hstep : ∀ n p, Cartesian.time 2 p ≤ σ n → φ (n+1) p = φ n p)
    {n : ℕ} {p : Cartesian.Space 2} (hp : Cartesian.time 2 p ≤ σ n) :
    stablePosition σ φ f p = φ n p := by
  classical
  have h : ∃ k, Cartesian.time 2 p ≤ σ k := ⟨n,hp⟩
  unfold stablePosition
  rw [dif_pos h]
  have hEq (m k : ℕ) (hmk : m ≤ k) (ht : Cartesian.time 2 p ≤ σ m) : φ k p = φ m p := by
    induction k,hmk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (hstep k p (ht.trans (hσ hk))).trans ih
  exact (hEq (Nat.find h) n (Nat.find_min' h hp) (Nat.find_spec h)).symm

theorem stablePosition_germ {σ : ℕ → ℝ} {φ : ℕ → Cartesian.Space 2 → ℝ} {f : Cartesian.Space 2 → ℝ}
    (hσ : Monotone σ)
    (hstep : ∀ n p, Cartesian.time 2 p ≤ σ n → φ (n+1) p = φ n p)
    {n : ℕ} {p : Cartesian.Space 2} (hp : Cartesian.time 2 p < σ n) :
    stablePosition σ φ f =ᶠ[𝓝 p] φ n := by
  filter_upwards [(isOpen_lt (Cartesian.time 2).continuous continuous_const).mem_nhds hp] with w hw
  exact stablePosition_at hσ hstep hw.le

theorem stablePosition_periodic {σ : ℕ → ℝ} {φ : ℕ → Cartesian.Space 2 → ℝ} {f : Cartesian.Space 2 → ℝ}
    {B : Box} (j : Fin 2) (hφ : ∀ n, Function.Periodic (φ n) (B.shift j))
    (hf : Function.Periodic f (B.shift j)) : Function.Periodic (stablePosition σ φ f) (B.shift j) := by
  classical
  intro p
  unfold stablePosition
  simp only [time_shift_pressure]
  split
  · rename_i h
    exact hφ (Nat.find h) p
  · exact hf p

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.stablePosition_germ

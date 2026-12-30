import MHDFourCusp.PressureAlgebra
import MHDFourCusp.PressureDensity

/-!
# Initial energy on a pressure slice

The estimate only requires bounds on ordinary derivatives evaluated
at that time. The constant is independent of the minimum spacing.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (UniformTest testedCost topWords lowPower)
open scoped ContDiff
open Cusp.Equivalence (Compare)
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

theorem mass_at {f g : Point → ℝ} (hf : b.Joint f) (hg : b.Joint g)
    (ht : t ∈ Icc b.start b.stop)
    (h : ∀ z ∈ Icc b.lo b.hi, f (event t z) ≤ g (event t z)) :
    b.mass f t ≤ b.mass g t :=
  MeasureTheory.setIntegral_mono_on (hf.integrable ht) (hg.integrable ht) measurableSet_Icc
    (fun z hz => mul_le_mul_of_nonneg_left (h z hz) (sq_nonneg _))

def sliceBound (b : Box) (q : Chart) (N : ℕ) (B t : ℝ) : Prop :=
  ∀ α ∈ positive N, ∀ z ∈ Icc b.lo b.hi,
    ‖jet α (state q) (event t z)‖ ≤ B ∧ |jet α q.Φ (event t z)| ≤ B

def input (b : Box) (N : ℕ) (B t : ℝ) :=
  ((positive N).card : ℝ) * (10 * B^2 * b.mass (fun _ => 1) t)

variable (h : Tube b q cut u r R D c₀)
include h

theorem power_small (ht : t ∈ Icc b.start b.stop) (α : Word) :
    w b q α t ≤ 1 :=
  Real.rpow_le_one (h.clock.pos t ht).le (h.mu_le_one ht)
    (mul_nonneg (by norm_num) (Weights.b_nonneg _ _ _))

theorem power_top (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (ha : α.length = N) :
    w b q α t ≤ μ b q t := by
  have hl : 1 ≤ 2 * lowPower 3 none α := by
    have hp : 0 ≤ Top.count α := Nat.cast_nonneg _
    have he : lowPower 3 none α = Weights.b (Weights.s₀ 3) N (Top.count α) := by
      rw [lowPower,ha,Top.count_eq]
      rfl
    rw [he, Weights.b]
    have hh := le_max_right (0:ℝ) (Weights.degree N (Top.count α) - 6/5 * Weights.s₀ 3)
    unfold Weights.degree at hh ⊢
    linarith only [hh,hN,hp]
  exact (Real.rpow_le_rpow_of_exponent_ge (h.clock.pos t ht) (h.mu_le_one ht) hl).trans_eq
    (Real.rpow_one _)

theorem slice_input (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    {B : ℝ} (hb : sliceBound b q N B t) :
    direct b q N t ≤ input b N B t := by
  have ho : b.Joint (fun _ => (1:ℝ)) := continuousOn_const
  have hw (α : Word) (ha : α ∈ positive N) :
      w b q α t * b.mass (raw q N α) t ≤ 10 * B^2 * b.mass (fun _ => 1) t := by
    rw [← b.mass_const_mul,← b.mass_const_mul (10*B^2)]
    apply mass_at ((raw_joint h N α).const_mul _) (ho.const_mul _) ht
    intro z hz
    rw [mul_one]
    exact PressureAlgebra.entrance (h.smooth t ht z hz).valid.positive
      (h.upper t ht z hz) (power_small h ht α) N α.length
      (fun hn => (power_top h ht hN hn).trans (h.lower ht hz))
      _ _ (hb α ha z hz).1 (hb α ha z hz).2
  have hu := Finset.sum_le_sum hw
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  exact hu

theorem entrance_energy (a : Bounds b q cut ν δ c L)
    (g : UniformTest (symbols q.e) Top.form K M H)
    (hk : b.On (fun x => state q x ∈ K))
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    {B : ℝ} (hb : sliceBound b q N B b.start) :
    energy b q cut ν N b.start ≤ constant M H * input b N B b.start := by
  have ht := left_mem_Icc.mpr b.time
  exact (compare h a g hk N ht).forward.trans (mul_le_mul_of_nonneg_left
    (slice_input h ht hN hb) (zero_le_one.trans (constant_one g)))

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

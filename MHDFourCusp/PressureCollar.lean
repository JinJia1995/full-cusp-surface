import MHDFourCusp.PressureCollarMass

/-!
# All regular collar terms of the hierarchy

The extra factor μ^(-4/5) in front of the top flux does not cause
growth. The weight of each top word supplies at least one power of
μ. Thus the bound below is uniform even as the interior minimum tends
to zero, provided the collar data stay regular.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph)
open StripNorm (UniformTest topWords lowPower)
open scoped ContDiff
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν j P B : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

def collars (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (t : ℝ) :=
  geoCollar b q N t +
    weighted b q (lower N) (fun α => b.collar ((graph q cut ν).current (field q α))) t +
      μ b q t ^ (-(4:ℝ)/5) * topCollar b q N t

def collarPrice (b : Box) (N : ℕ) (P B : ℝ) :=
  (((positive N).card : ℝ) + (lower N).card + (topWords Index N).card) * oneCollar b P B

theorem collarPrice_nonneg (hp : 0 ≤ P) (b : Box) (N : ℕ) (B : ℝ) :
    0 ≤ collarPrice b N P B :=
  mul_nonneg (by positivity) (oneCollar_nonneg hp b B)

private theorem sum_le_card {S : Finset Word} {f : Word → ℝ} {C : ℝ}
    (hf : ∀ α ∈ S, f α ≤ C) :
    ∑ α ∈ S, f α ≤ (S.card : ℝ) * C := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum hf

variable (h : Tube b q cut u r R D c₀)
include h

theorem collar_top_weight (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (hα : α ∈ topWords Index N) :
    μ b q t ^ (-(4:ℝ)/5) * Top.weight b q N α t ≤ 1 := by
  have hm := h.clock.pos t ht
  rw [← top_weight b q hα]
  refine (mul_le_mul_of_nonneg_left (power_top h ht hN (StripNorm.mem_topWords.mp hα))
    (Real.rpow_pos_of_pos hm _).le).trans ?_
  rw [← Real.rpow_add_one hm.ne']
  exact Real.rpow_le_one hm.le (h.mu_le_one ht) (by norm_num)

theorem collar_uniform_bound (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hp : 0 ≤ P)
    (p : CollarRange q.e K j P) (hk : b.On (fun x => state q x ∈ K))
    (v : CollarData b q cut ν N j B t) :
    collars b q cut ν N t ≤ collarPrice b N P B := by
  have hm := h.clock.pos t ht
  have he := fun {α : Word} (hα : α ∈ positive N) => collar_word h ht hp p hk v hα
  have hw (α : Word) (F : ℝ) (hf : |F| ≤ oneCollar b P B) :
      w b q α t * F ≤ oneCollar b P B :=
    (mul_le_mul_of_nonneg_left (le_abs_self F) (Real.rpow_pos_of_pos hm _).le).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (power_small h ht α)).trans hf)
  unfold collars collarPrice topCollar
  rw [add_mul,add_mul,Finset.mul_sum]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact sum_le_card (S := positive N)
      (f := fun α => w b q α t * b.collar (Geometry.current q α) t)
      fun α hα => hw α _ (he hα).1
  · exact sum_le_card (S := lower N)
      (f := fun α => w b q α t * b.collar ((graph q cut ν).current (field q α)) t)
      fun α hα => hw α _ (he (Finset.mem_union_left _ hα)).2.1
  · refine sum_le_card fun α hα => ?_
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (abs_nonneg _) (collar_top_weight h ht hN hα)).trans
      (he (Finset.mem_union_right _ hα)).2.2

theorem collar_bound (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hp : 0 ≤ P)
    (p : CollarRange q.e K j P) (hk : b.On (fun x => state q x ∈ K))
    (v : CollarData b q cut ν N j B t) :
    collars b q cut ν N t ≤ collarPrice b N P B * μ b q t ^ (-(9:ℝ)/10) := by
  refine (collar_uniform_bound h ht hN hp p hk v).trans
    (le_mul_of_one_le_right (collarPrice_nonneg hp b N B) ?_)
  have hu := Real.rpow_le_rpow_of_exponent_ge (h.clock.pos t ht) (h.mu_le_one ht)
    (show -(9:ℝ)/10 ≤ 0 by norm_num)
  rwa [Real.rpow_zero] at hu

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

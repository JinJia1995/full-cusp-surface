import MHDFourCusp.PressureCollarUnits
import MHDFourCusp.PressureTrial
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (topWords)
open Top (Tube μ)
variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L j P B : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q}
variable (h : Tube b q cut u r R D c₀)
include h
theorem collar_word_units {e : PressureRows.Eigen} {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (eq : q.e = e.scaled ε) (ht : t ∈ Icc b.start b.stop) (hp : 0 ≤ P)
    (p : CollarUnits e K j P) (hk : b.On (fun x => LowerMatrix.normalized ε (state q x) ∈ K))
    (v : CollarData b q cut ν N j B t) (hα : α ∈ positive N) :
    |b.collar (Geometry.current q α) t| ≤ oneCollar b P B ∧
    |b.collar ((graph q cut ν).current (field q α)) t| ≤ oneCollar b P B ∧
    |b.collar (Top.current q α) t| ≤ oneCollar b P B := by
  have hh (z) (hz : z ∈ Icc b.lo b.hi) (hcut : b.slope z ≠ 0) :
      |Geometry.current q α .a (event t z)| ≤ P * B^2 ∧
      |(graph q cut ν).current (field q α) .a (event t z)| ≤ P * B^2 ∧
      |Top.current q α .a (event t z)| ≤ P * B^2 := by
    obtain ⟨hj,hm,hw⟩ := v z hz hcut
    obtain ⟨hg,hl,hu⟩ := p he hu eq (h.smooth t ht z hz) (hk t ht z hz) hj cut ν hm α
    have hr := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hw α hα) 2) hp
    exact ⟨hg.trans hr,hl.trans hr,hu.trans hr⟩
  exact ⟨collar_integral fun z hz he => (hh z hz he).1,
    collar_integral fun z hz he => (hh z hz he).2.1,
    collar_integral fun z hz he => (hh z hz he).2.2⟩

omit h in
private theorem sum_le_card {S : Finset Word} {f : Word → ℝ} {C : ℝ}
    (hf : ∀ α ∈ S, f α ≤ C) :
    ∑ α ∈ S, f α ≤ (S.card : ℝ) * C := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum hf


theorem collar_uniform_bound_units {e : PressureRows.Eigen} {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (eq : q.e = e.scaled ε) (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hp : 0 ≤ P)
    (p : CollarUnits e K j P) (hk : b.On (fun x => LowerMatrix.normalized ε (state q x) ∈ K))
    (v : CollarData b q cut ν N j B t) :
    collars b q cut ν N t ≤ collarPrice b N P B := by
  have hm := h.clock.pos t ht
  have he := fun {α : Word} (hα : α ∈ positive N) => collar_word_units h he hu eq ht hp p hk v hα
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

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.collar_uniform_bound_units

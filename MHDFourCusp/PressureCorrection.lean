import MHDFourCusp.PressureEntryCost

/-!
# Absorbing the coefficient variation of the lower longitudinal column

The derivative hitting M, V or a transverse matrix acts on the original
column. The corresponding quadratic form retains the factor J. We can
therefore sum this contribution over the lower orders without a loss
in the minimum or a factor counting the words.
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

def coefficientCost (H P : ℝ) := 2 * (H * LocalOperator.changeCost (Fin 2) P ^ 2)

variable {P CD : ℝ}

theorem coefficientCost_nonneg (h : 1 ≤ H) (P : ℝ) : 0 ≤ coefficientCost H P :=
  mul_nonneg zero_le_two (mul_nonneg (zero_le_one.trans h) (sq_nonneg _))

theorem correction_point (hs : Smooth q x) (hj : q.J x ≤ 1)
    (g : UniformTest (symbols q.e) Top.form K M H) (s : Top.Range q.e K D P CD)
    (hk : state q x ∈ K) (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D)
    (N : ℕ) (α : Word) :
    correction q α x ≤ coefficientCost H P * raw q N α x := by
  have hb := (hs.first_bound s hk hd).1
  have ha (i : Fin 2) : part q (coeffSide q α i) x ≤
      H * LocalOperator.changeCost (Fin 2) P ^ 2 * raw q N α x :=
    PressureAlgebra.variation_square hb (g.form _ hk) hs.valid.positive.le hj
      (jet α (state q) x) (jet α q.Φ x) N α.length (.y i)
  rw [coefficientCost,mul_assoc,two_mul]
  exact add_le_add (ha 0) (ha 1)

def lowerRest (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) : Term := fun α t =>
  let f := graph q cut ν
  b.mass (f.errors (field q α) (source q α)) t + b.collar (f.current (field q α)) t

theorem weighted_inclusion {S T : Finset Word} (hst : S ⊆ T)
    {f : Term} (hp : ∀ α, 0 ≤ f α t) (hm : 0 < μ b q t) :
    weighted b q S f t ≤ weighted b q T f t :=
  Finset.sum_le_sum_of_subset_of_nonneg hst
    (fun α _ _ => mul_nonneg (Real.rpow_pos_of_pos hm _).le (hp α))

variable (h : Tube b q cut u r R D c₀)
include h

theorem correction_paid (g : UniformTest (symbols q.e) Top.form K M H)
    (s : Top.Range q.e K D P CD) (hk : b.On (fun x => state q x ∈ K))
    (N : ℕ) (ht : t ∈ Icc b.start b.stop) :
    weighted b q (lower N) (fun α => b.mass (correction q α)) t ≤
      coefficientCost H P * direct b q N t := by
  have hm := h.clock.pos t ht
  have he : weighted b q (lower N) (fun α => b.mass (raw q N α)) t ≤ direct b q N t :=
    weighted_inclusion Finset.subset_union_left
      (fun α => Box.mass_nonneg (fun t ht z hz => raw_pos (h.smooth _ ht _ hz) N α) ht) hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (coefficientCost_nonneg g.metric P))
  unfold weighted
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun α _ => ?_)
  rw [mul_left_comm (coefficientCost H P),← b.mass_const_mul (coefficientCost H P)]
  refine mul_le_mul_of_nonneg_left
    ((correction_joint h α).mass_le ((raw_joint h N α).const_mul _) ?_ ht)
    (Real.rpow_pos_of_pos hm _).le
  exact fun s' hs z hz => correction_point (h.smooth _ hs _ hz)
    (h.upper _ hs _ hz) g s (hk _ hs _ hz) (h.derivative _ hs _ hz) N α

theorem lower_paid (g : UniformTest (symbols q.e) Top.form K M H)
    (s : Top.Range q.e K D P CD) (hk : b.On (fun x => state q x ∈ K))
    (a : Bounds b q cut ν δ c L) (N : ℕ) (ht : t ∈ Icc b.start b.stop) :
    weighted b q (lower N) (remaining b q cut ν) t ≤
      weighted b q (lower N) (lowerRest b q cut ν) t +
        2 * μ b q t ^ ((9:ℝ)/10) * coefficientCost H P * constant M H *
          energy b q cut ν N t := by
  let V := fun α => b.mass (correction q α)
  let F := 2 * μ b q t ^ ((9:ℝ)/10)
  have hh : 0 ≤ F := mul_nonneg zero_le_two (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le
  have hu := (correction_paid h g s hk N ht).trans (mul_le_mul_of_nonneg_left
    (compare h a g hk N ht).reverse (coefficientCost_nonneg g.metric P))
  have he : weighted b q (lower N) (remaining b q cut ν) t =
      weighted b q (lower N) (lowerRest b q cut ν) t + F * weighted b q (lower N) V t := by
    unfold weighted
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    change w b q α t * (lowerRest b q cut ν α t + F * V α t) = _
    rw [mul_add,mul_left_comm (w b q α t) F]
    rfl
  rw [he]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left hu hh).trans_eq (by unfold F; ring)

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

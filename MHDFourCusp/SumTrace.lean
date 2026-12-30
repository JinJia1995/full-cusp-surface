import MHDFourCusp.CurrentSum

/-!
# Weighted comparison for a finite family of derivatives

Only the current contains the powers of the amplitude. The norms
at the two ends are the ordinary unweighted sums of squares.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {ι : Type} [Fintype ι] {x : Point} {U : Field} {Y W : ι → Field}
  {K : Set State} {C c A θ L κ m s : ℝ} {R G : ℝ → ℝ}

def squares (R : ℝ → ℝ) (s : ℝ) (Y : ι → Field) (z : Space) :=
  squareSum Y (push R (event s z))

def energy (R : ℝ → ℝ) (s : ℝ) (Y : ι → Field) := ∫ z in cylinder, squares R s Y z

theorem continuous_squares (hr : Region R)
    (hw : ∀ i, under R θ (fun x => ContDiffAt ℝ 1 (W i) x))
    (hs : s ∈ Icc 0 θ) : ContinuousOn (squares R s W) cylinder :=
  continuousOn_finset_sum _ (fun i _ => cont_square hr (hw i) hs)

structure Collection (K : Set State) (R G : ℝ → ℝ) (θ C A m : ℝ)
    (U : Field) (W Y : ι → Field) : Prop where
  time : θ ∈ Icc (0:ℝ) 1
  graph : Region R
  coeff : Continuous G
  nonneg : ∀ t, 0 ≤ G t
  solution : Solution K R θ U
  smooth : ∀ i, under R θ (fun x => ContDiffAt ℝ 1 (W i) x)
  scaled : ∀ i, under R θ (fun x => ContDiffAt ℝ 1 (Y i) x)
  periods : ∀ i, periodic (Y i)
  pos : 0 < A
  floor : 0 < m
  below : ∀ x, m * squareSum W x ≤ squareSum Y x
  above : ∀ x, squareSum Y x ≤ squareSum W x
  control : under R θ (fun x => Controlled U Y x C (G (clock x)) A)

namespace Collection
variable (a : CurrentBounds K c C) (h : Collection K R G θ C A m U W Y)
include a h

theorem along : Along R (fun t => sumCost ι c C A * G t) θ (totalCurrent U Y) := by
  refine ⟨h.time,h.graph,continuous_const.mul h.coeff,?_,?_,?_,?_⟩
  · exact fun t ht z hz => addFlux_smooth (fun i =>
      current_smooth (a.positive (h.solution.values t ht z hz))
        (h.solution.smooth t ht z hz) (h.scaled i t ht z hz))
  · intro j x
    exact Finset.sum_congr rfl fun i _ =>
      current_periodic (h.solution.periods j) (h.periods i j) (.y j) x
  · exact fun t ht z hz => addFlux_speed fun i => a.speed (h.solution.values t ht z hz) (Y i)
  · exact fun t ht z hz => a.sum_div (h.solution.values t ht z hz)
      (h.solution.smooth t ht z hz) (fun i => h.scaled i t ht z hz)
      (h.nonneg _) h.pos (h.control t ht z hz)

theorem estimate (hr : ∀ y, R y ≤ L) (hk : 0 < κ)
    (hd : ∀ t ∈ Icc 0 L, κ ≤ damp (fun t => sumCost ι c C A * G t) t)
    (hi : IntegrableOn (squares R 0 W) cylinder) :
    IntegrableOn (squares R θ W) cylinder ∧
      energy R θ W ≤ (8*C/c) * (κ*m)⁻¹ * energy R 0 W := by
  have h₀ := left_mem_Icc.mpr h.time.1
  have h₁ := right_mem_Icc.mpr h.time.1
  have ha := h.along a
  have hg : IntegrableOn (fun z => C * squares R 0 W z) cylinder := Integrable.const_mul hi _
  obtain ⟨e₀,b₀⟩ := squeeze (ha.continuous h₀) (fun _ hz => ha.nonneg h₀ hz) hg
    (fun z hz => (a.sum_upper (h.solution.values _ h₀ z hz) Y).trans
      (mul_le_mul_of_nonneg_left (h.above _) a.upper_pos.le))
  rw [integral_const_mul] at b₀
  obtain ⟨e₁,b₁⟩ := ha.compare hr hk hd e₀
  have hf : IntegrableOn (fun z => (c*m)⁻¹ * trace R θ (totalCurrent U Y) z) cylinder :=
    Integrable.const_mul e₁ _
  have hp := mul_pos a.lower_pos h.floor
  obtain ⟨et,bt⟩ := squeeze (continuous_squares h.graph h.smooth h₁)
    (fun _ _ => squareSum_nonneg _ _) hf (fun z hz => by
      rw [le_inv_mul_iff₀ hp,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h.below _) a.lower_pos.le).trans
        (a.sum_lower (h.solution.values _ h₁ z hz) _))
  rw [integral_const_mul] at bt
  refine ⟨et,bt.trans ?_⟩
  have hc := b₁.trans (div_le_div_of_nonneg_right b₀ (by positivity))
  exact (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hp.le)).trans_eq (by
    unfold energy
    simp only [div_eq_mul_inv,mul_inv]
    ring)

end Collection
end MHDFourCusp.MHD.CartesianEnergy
end

import MHDFourCusp.LowerCore
import MHDFourCusp.LowerRowUnweighted
import MHDFourCusp.PressureCoreProjection

/-!
# A common pointwise bound for the lower words

A time derivative of the whole state need not be bounded by the
instantaneous energy without a loss of √J. For the lower words we add
the favorable Z,Y terms from the compression equation. We use this
quantity only in the core estimate and return the terms immediately.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerTest
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (w positive lower raw)
open Recovery.Product (power Data density size scale Coefficients LowerUniform)
open StripNorm (UniformTest)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {U P m A J₀ : ℝ}

open LowerRows (columnPrice)
open Recovery.Product (lower_pos)

open PressureRows (Eigen)
open LowerMatrix (normalized)
open Recovery.Product (lower_pos)

variable {e : Eigen} {ε : ℝ}
    (test : UniformTest (symbols e) Top.form K M H)
    (hz : normalized ε (state q x) ∈ K)
    (d : Data q N m U x)

include test hz in
theorem metric_fixed (v : State) :
    Equivalence.Compare H (Top.A q x v v) (‖v‖^2) :=
  test.form _ hz v

include test hz in
theorem yz_nonneg_fixed (cut : ℝ → ℝ) (ν : ℝ) (α : Word) : 0 ≤ yz q cut ν α x :=
  add_nonneg (StripNorm.form_nonneg (metric_fixed test hz) (Top.Z q α x))
    (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
      StripNorm.form_nonneg (metric_fixed test hz) ((Top.c q x).Y (field q α x) i))

include test hz in
theorem total_nonneg_fixed (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m : ℝ) :
    0 ≤ total q cut ν N m x :=
  Finset.sum_nonneg fun α _ => mul_nonneg (sq_nonneg _) (yz_nonneg_fixed test hz cut ν α)

include test hz d in
theorem pool_pos_fixed (cut : ℝ → ℝ) (ν : ℝ) :
    0 ≤ pool q cut ν N m x :=
  add_nonneg (mul_nonneg (zero_le_one.trans (rho_one d.pos d.small)) d.density_nonneg)
    (total_nonneg_fixed test hz cut ν N m)

include test in
theorem column_nonneg_fixed :
    0 ≤ columnPrice M H := zero_le_one.trans (LowerRows.columnPrice_one test.major test.metric)

include test hz d in
theorem major_sq_fixed (cut : ℝ → ℝ) (ν : ℝ) :
    major q cut ν N m M H x ^ 2 = columnPrice M H * pool q cut ν N m x :=
  Real.sq_sqrt (mul_nonneg (column_nonneg_fixed test) (pool_pos_fixed test hz d cut ν))

include test hz d in
theorem jet_major_fixed (he : 0 < ε) (hε : ε ≤ 1) (heq : q.e = e.scaled ε)
    (cut : ℝ → ℝ) (ν : ℝ) (α : Word) (ha : α ∈ lower N) :
    weight m α * jetNorm q x α ≤ major q cut ν N m M H x := by
  have hh := LowerRows.unweighted_fixed d.smooth d.upper he hε heq test hz cut ν N α
  have ht : (weight m α)^2 * yz q cut ν α x ≤ total q cut ν N m x :=
    Finset.single_le_sum (f := fun β => (weight m β)^2 * yz q cut ν β x)
      (fun β _ => mul_nonneg (sq_nonneg _) (yz_nonneg_fixed test hz cut ν β)) ha
  have hr : (weight m α)^2 * raw q N α x ≤ ρ m * density q N m x := by
    rw [square d.pos]
    exact (d.column (lower_pos ha) (Hierarchy.below ha).le).trans
      (le_mul_of_one_le_left d.density_nonneg (rho_one d.pos d.small))
  apply (sq_le_sq₀ (mul_nonneg (weight_nonneg d.pos _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
  change (weight m α * jetNorm q x α)^2 ≤ (major q cut ν N m M H x)^2
  rw [major_sq_fixed test hz d cut ν, mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  rw [mul_left_comm,add_assoc,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hr ht) (column_nonneg_fixed test)

include test hz d in
theorem boost_fixed (cut : ℝ → ℝ) (ν : ℝ) :
    m ^ (-(3:ℝ)/10) * size q N m x ≤ major q cut ν N m M H x := by
  apply (sq_le_sq₀ (mul_nonneg (Real.rpow_pos_of_pos d.pos _).le
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  change (m ^ (-(3:ℝ)/10) * size q N m x)^2 ≤ (major q cut ν N m M H x)^2
  rw [major_sq_fixed test hz d cut ν, mul_pow, Recovery.Product.sq_weight d.pos.le,
    d.size_sq]
  have he := Real.rpow_le_rpow_of_exponent_ge d.pos d.small
    (show -(9:ℝ)/10 ≤ 2 * (-3/10) by norm_num)
  exact ((mul_le_mul_of_nonneg_right he d.density_nonneg).trans
    (le_add_of_nonneg_right (total_nonneg_fixed test hz cut ν N m))).trans
      (le_mul_of_one_le_left (pool_pos_fixed test hz d cut ν)
        (LowerRows.columnPrice_one test.major test.metric))

def projectedErrNorm (q : Chart) (x : Point) (α : Word) :=
  ‖CoreProjection.project (error α (operator q.e) (forcing q.e) (state q) x)‖

include test hz d in
theorem together_fixed (he : 0 < ε) (hε : ε ≤ 1) (heq : q.e = e.scaled ε)
    (cut : ℝ → ℝ) (ν : ℝ) (ha : α ∈ lower N) {C : ℝ} (hC : 0 ≤ C)
    (herror : weight m α * projectedErrNorm q x α ≤ C *
      (major q cut ν N m M H x + m ^ (-(3:ℝ)/10) * size q N m x)) :
    weight m α * (jetNorm q x α + projectedErrNorm q x α) ≤
      (1 + 2*C) * major q cut ν N m M H x := by
  rw [mul_add]
  have hJ := jet_major_fixed test hz d he hε heq cut ν α ha
  have hb := boost_fixed test hz d cut ν
  have hp := mul_le_mul_of_nonneg_left (add_le_add (le_refl (major q cut ν N m M H x)) hb) hC
  linarith only [hJ, herror, hp]

end MHDFourCusp.MHD.PressureWord.LowerTest
end

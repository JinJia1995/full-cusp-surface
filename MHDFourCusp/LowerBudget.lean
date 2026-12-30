import MHDFourCusp.LowerTransport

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

def yz (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (α : Word) (x : Point) :=
  (graph q cut ν).squareZ (field q α) x + (graph q cut ν).squareY (field q α) x

def total (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m : ℝ) (x : Point) :=
  ∑ α ∈ lower N, (weight m α)^2 * yz q cut ν α x

def pool (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m : ℝ) (x : Point) :=
  ρ m * density q N m x + total q cut ν N m x

def major (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m M H : ℝ) (x : Point) :=
  √(columnPrice M H * pool q cut ν N m x)

theorem column_nonneg (g : UniformTest (symbols q.e) Top.form K M H) :
    0 ≤ columnPrice M H := zero_le_one.trans (LowerRows.columnPrice_one g.major g.metric)

variable (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
include g hk

theorem yz_nonneg (cut : ℝ → ℝ) (ν : ℝ) (α : Word) : 0 ≤ yz q cut ν α x :=
  add_nonneg (StripNorm.form_nonneg (g.form _ hk) (Top.Z q α x))
    (Finset.sum_nonneg (s := Finset.univ) fun i _ =>
      StripNorm.form_nonneg (g.form _ hk) ((Top.c q x).Y (field q α x) i))

theorem mz_nonneg (cut : ℝ → ℝ) (ν : ℝ) (α : Word) :
    0 ≤ (graph q cut ν).squareM (field q α) x :=
  StripNorm.form_nonneg (g.form _ hk) ((Top.c q x).M (Top.Z q α x))

theorem total_nonneg (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m : ℝ) :
    0 ≤ total q cut ν N m x :=
  Finset.sum_nonneg fun α _ => mul_nonneg (sq_nonneg _) (yz_nonneg g hk cut ν α)

variable (d : Data q N m U x)
include d

theorem density_le (cut : ℝ → ℝ) (ν : ℝ) :
    density q N m x ≤ pool q cut ν N m x :=
  (le_mul_of_one_le_left d.density_nonneg (rho_one d.pos d.small)).trans
    (le_add_of_nonneg_right (total_nonneg g hk cut ν N m))

theorem pool_pos (cut : ℝ → ℝ) (ν : ℝ) : 0 ≤ pool q cut ν N m x :=
  d.density_nonneg.trans (density_le g hk d cut ν)

theorem major_sq (cut : ℝ → ℝ) (ν : ℝ) :
    major q cut ν N m M H x ^ 2 = columnPrice M H * pool q cut ν N m x :=
  Real.sq_sqrt (mul_nonneg (column_nonneg g) (pool_pos g hk d cut ν))

theorem jet_major (cut : ℝ → ℝ) (ν : ℝ) (α : Word) (ha : α ∈ lower N) :
    weight m α * jetNorm q x α ≤ major q cut ν N m M H x := by
  have hh := LowerRows.unweighted d.smooth d.upper g hk cut ν N α
  have ht : (weight m α)^2 * yz q cut ν α x ≤ total q cut ν N m x :=
    Finset.single_le_sum (f := fun β => (weight m β)^2 * yz q cut ν β x)
      (fun β _ => mul_nonneg (sq_nonneg _) (yz_nonneg g hk cut ν β)) ha
  have hr : (weight m α)^2 * raw q N α x ≤ ρ m * density q N m x := by
    rw [square d.pos]
    exact (d.column (lower_pos ha) (Hierarchy.below ha).le).trans
      (le_mul_of_one_le_left d.density_nonneg (rho_one d.pos d.small))
  apply (sq_le_sq₀ (mul_nonneg (weight_nonneg d.pos _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg (column_nonneg g) (pool_pos g hk d cut ν)),mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
  rw [mul_left_comm,add_assoc,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hr ht) (column_nonneg g)

theorem boost (cut : ℝ → ℝ) (ν : ℝ) :
    m ^ (-(3:ℝ)/10) * size q N m x ≤ major q cut ν N m M H x := by
  apply (sq_le_sq₀ (mul_nonneg (Real.rpow_pos_of_pos d.pos _).le
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg (column_nonneg g) (pool_pos g hk d cut ν)),mul_pow,Recovery.Product.sq_weight d.pos.le,Real.sq_sqrt d.density_nonneg]
  have he := Real.rpow_le_rpow_of_exponent_ge d.pos d.small
    (show -(9:ℝ)/10 ≤ 2 * (-3/10) by norm_num)
  exact ((mul_le_mul_of_nonneg_right he d.density_nonneg).trans
    (le_add_of_nonneg_right (total_nonneg g hk cut ν N m))).trans
      (le_mul_of_one_le_left (pool_pos g hk d cut ν)
        (LowerRows.columnPrice_one g.major g.metric))

def ratio (N : ℕ) (U A : ℝ) := 1 + 2*|Recovery.Product.lowerCost N U A|

theorem together (p : LowerUniform q.e K N U A) (cut : ℝ → ℝ) (ν : ℝ)
    (ha : α ∈ lower N) :
    weight m α * (jetNorm q x α + errNorm q x α) ≤
      ratio N U A * major q cut ν N m M H x := by
  have ht : 0 ≤ major q cut ν N m M H x := Real.sqrt_nonneg _
  have hh := p.lower_bound d hk ht (jet_major g hk d cut ν) ha
  have hy := boost g hk d cut ν
  have hx := jet_major g hk d cut ν α ha
  have hv := mul_le_mul (le_abs_self (Recovery.Product.lowerCost N U A))
    (add_le_add (le_refl (major q cut ν N m M H x)) hy)
    (add_nonneg ht (mul_nonneg (Real.rpow_pos_of_pos d.pos _).le (Real.sqrt_nonneg _))) (abs_nonneg _)
  rw [mul_add,ratio]
  have hh' : weight m α * errNorm q x α ≤ _ := hh.trans hv
  linarith only [hh',hx]

end MHDFourCusp.MHD.PressureWord.LowerTest
end

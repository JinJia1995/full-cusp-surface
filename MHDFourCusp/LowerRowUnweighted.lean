import MHDFourCusp.PressureDensity
import MHDFourCusp.SmallDensity

/-!
# Recovering the entire lower column without a spacing weight

The commuted pressure constraint removes the kernel of the normal
symbol on V. The slope part of the standard density pays for the
difference between Y and W. Thus the unweighted spacetime estimate
on Z and Y also controls every unweighted state column.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerRows
open Cusp StripNorm LocalOperator
open PressureRows (Chart)
open PressureEnergy (Coeff Col Errors Change Graph Dir)
open PressureEnergy.Solution (graph)
open scoped ContDiff

variable {q : Chart} {x : Point} {K : Set Q} {M H : ℝ}

def columnPrice (M H : ℝ) := 1 + ((2 * M + 1) * M * (2 * M + 1)) * H

theorem columnPrice_one (hm : 1 ≤ M) (hh : 1 ≤ H) : 1 ≤ columnPrice M H := by
  have hM := zero_le_one.trans hm
  have hH := zero_le_one.trans hh
  exact le_add_of_nonneg_right (by positivity)

private theorem whole (w : Q) (p : ℝ) :
    ‖w‖^2 ≤ StripNorm.base w p + StripNorm.state w := by
  have he : ‖w‖ = ‖((w.1,w.2.1),w.2.2)‖ := by simp only [Prod.norm_def, max_assoc]
  rw [he]
  exact (pair_sq _).trans (add_le_add (basic_sq w p) (state_sq w))

private theorem missing (w : Q) (p : ℝ) :
    Equivalence.sq (StripNorm.column w).k ≤ StripNorm.base w p :=
  le_add_of_nonneg_left
    (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

theorem z_sq (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
    (cut : ℝ → ℝ) (ν : ℝ) (α : Word) :
    ‖Top.Z q α x‖^2 ≤ H * (graph q cut ν).squareZ (field q α) x :=
  (g.form _ hk (Top.Z q α x)).reverse

theorem mz_sq (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
    (cut : ℝ → ℝ) (ν : ℝ) (α : Word) :
    ‖(Top.c q x).M (Top.Z q α x)‖^2 ≤ H * (graph q cut ν).squareM (field q α) x :=
  (g.form _ hk ((Top.c q x).M (Top.Z q α x))).reverse

theorem y_sq (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
    (cut : ℝ → ℝ) (ν : ℝ) (α : Word) :
    Equivalence.sq ((Top.c q x).Y (field q α x)) ≤
      H * (graph q cut ν).squareY (field q α) x :=
  (Equivalence.Compare.finset_sum (S := Finset.univ) g.metric
    (fun i _ => g.form _ hk ((Top.c q x).Y (field q α x) i))).reverse

private theorem combine {m h a b c d w r z y : ℝ}
    (hm : 1 ≤ m) (hh : 1 ≤ h) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hw : w ≤ r + a) (ha : a + d ≤ m * (b + c + d))
    (hb : b ≤ h * z) (hc : c ≤ h * y) (hd : 0 ≤ d) (hd' : d ≤ r) :
    w ≤ (1 + m * h) * (r + z + y) := by
  have hu : b + c + d ≤ h * (r + z + y) := by
    linarith only [hb, hc, hd', le_mul_of_one_le_left hr hh]
  have hv := ha.trans (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hm))
  linarith only [hw,hv,hd,hz,hy]

theorem unweighted (h : Smooth q x) (hj : q.J x ≤ 1)
    (g : UniformTest (symbols q.e) Top.form K M H) (hk : state q x ∈ K)
    (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (α : Word) :
    ‖jet α (state q) x‖^2 ≤ columnPrice M H * (Hierarchy.raw q N α x +
      (graph q cut ν).squareZ (field q α) x + (graph q cut ν).squareY (field q α) x) := by
  have hp := h.valid.positive.le
  obtain ⟨d,hd,hc⟩ := g.estimates
  obtain ⟨hb,hl⟩ := hc _ hk hp hj
  have hu := Equivalence.equivlow (c := Top.c q x) (u := field q α x)
    hb hd hl (h.gauge_V α)
  let w := jet α (state q) x
  let p := jet α q.Φ x
  have hr : StripNorm.base w p ≤ Hierarchy.raw q N α x := base_le w p hp
  have hv : ‖w‖^2 ≤ Hierarchy.raw q N α x + StripNorm.state w :=
    (whole w p).trans (add_le_add hr le_rfl)
  have hz : 0 ≤ (graph q cut ν).squareZ (field q α) x :=
    form_nonneg (g.form _ hk) (Top.Z q α x)
  have hy : 0 ≤ (graph q cut ν).squareY (field q α) x :=
    Finset.sum_nonneg (s := Finset.univ) fun i _ => form_nonneg (g.form _ hk) ((Top.c q x).Y (field q α x) i)
  exact combine hu.one g.metric (Hierarchy.raw_pos h N α) hz hy hv hu.reverse
    (z_sq g hk cut ν α) (y_sq g hk cut ν α) (Equivalence.sq_nonnegative _)
    ((missing w p).trans hr)


/-- Keep the ordinary raw geometry but recover the state residuals
in the fixed unit. In particular the lower pool does not need an
amplitude-dependent column price. -/
theorem unweighted_fixed (h : Smooth q x) (hj : q.J x ≤ 1)
    {ε : ℝ} {e : PressureRows.Eigen} (he : 0 < ε) (hε : ε ≤ 1)
    (heq : q.e = e.scaled ε)
    (g : UniformTest (symbols e) Top.form K M H)
    (hk : LowerMatrix.normalized ε (state q x) ∈ K)
    (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (α : Word) :
    ‖jet α (state q) x‖^2 ≤ columnPrice M H * (Hierarchy.raw q N α x +
      (graph q cut ν).squareZ (field q α) x + (graph q cut ν).squareY (field q α) x) := by
  let z := LowerMatrix.normalized ε (state q x)
  let c := (symbols e).coeff z
  let w := jet α (state q) x
  let w' := SmallDensity.scaled ε w
  let p := jet α q.Φ x
  have hp := h.valid.positive.le
  obtain ⟨d, hd, hreg⟩ := g.estimates
  obtain ⟨hb, hl⟩ := hreg _ hk hp hj
  have hcoeff : Top.c q x = SmallFrozen.scaleCoeff ε c :=
    SmallDensity.chart_coeff he.ne' heq (g.regular _ hk)
  have hlabel := h.gauge_V α
  change (Top.c q x).ℓ w.2.2.1 = 0 at hlabel
  rw [hcoeff] at hlabel
  change ε⁻¹ * c.ℓ w.2.2.1 = 0 at hlabel
  have hv0 : c.ℓ (StripNorm.column w').v = 0 :=
    (mul_eq_zero.mp hlabel).resolve_left (inv_ne_zero he.ne')
  have hu := Equivalence.equivlow (c := c) (u := StripNorm.column w') hb hd hl hv0
  have hbase : StripNorm.base w p ≤ Hierarchy.raw q N α x := base_le w p hp
  have hwhole : ‖w‖^2 ≤ Hierarchy.raw q N α x + StripNorm.state w :=
    (whole w p).trans (add_le_add hbase le_rfl)
  have hgeo : Equivalence.sq (StripNorm.column w').k ≤ Equivalence.sq (StripNorm.column w).k := by
    unfold Equivalence.sq
    apply Finset.sum_le_sum
    intro i _
    change ‖ε • (StripNorm.column w).k i‖^2 ≤ ‖(StripNorm.column w).k i‖^2
    rw [norm_smul, Real.norm_of_nonneg he.le]
    exact pow_le_pow_left₀ (mul_nonneg he.le (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) hε) 2
  have hY : (Top.c q x).Y (field q α x) = c.Y (StripNorm.column w') := by
    rw [hcoeff]
    exact SmallDensity.Y_eq ε c w
  have hZ : Top.Z q α x = c.Z (StripNorm.column w') := by
    change (Top.c q x).Z (StripNorm.column w) = _
    rw [hcoeff, SmallDensity.Z_eq]
  have hform := g.form _ hk
  change ∀ u, Equivalence.Compare H (Top.A q x u u) (‖u‖^2) at hform
  have hYmetric : Equivalence.sq (c.Y (StripNorm.column w')) ≤
      H * (graph q cut ν).squareY (field q α) x := by
    rw [← hY]
    exact (Equivalence.Compare.finset_sum (S := Finset.univ) g.metric
      (fun i _ => hform ((Top.c q x).Y (field q α x) i))).reverse
  have hZmetric : ‖c.Z (StripNorm.column w')‖^2 ≤
      H * (graph q cut ν).squareZ (field q α) x := by
    rw [← hZ]
    exact (hform (Top.Z q α x)).reverse
  have hz : 0 ≤ (graph q cut ν).squareZ (field q α) x := form_nonneg hform _
  have hy : 0 ≤ (graph q cut ν).squareY (field q α) x := by
    change 0 ≤ ∑ i : Fin 2, Top.A q x ((Top.c q x).Y (field q α x) i)
      ((Top.c q x).Y (field q α x) i)
    exact Finset.sum_nonneg (s := Finset.univ) fun i _ =>
      form_nonneg hform ((Top.c q x).Y (field q α x) i)
  exact combine hu.one g.metric (Hierarchy.raw_pos h N α) hz hy hwhole hu.reverse
    hZmetric hYmetric (Equivalence.sq_nonnegative _) (hgeo.trans ((missing w p).trans hbase))

end MHDFourCusp.MHD.PressureWord.LowerRows
end

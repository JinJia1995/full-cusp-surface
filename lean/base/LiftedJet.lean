import SmoothLift
import WeakCellLp

/-!
# Convergence of the lifted initial derivatives

The spacetime derivative of the lifted perturbation at time zero is
the corresponding spatial derivative on the cell. We separate the
scalar factor from the spatial row before passing to the L² limit.
Adding the fixed background then gives the required row of the full jet.
-/
namespace Cusp.Cartesian
open Set Strip Chain MeasureTheory Filter
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lifted_jet_eq (a b : Point n) (base : Space n → E) (hb : ContDiff ℝ ∞ base)
    (u : Point n → E) (hu : ContDiff ℝ ∞ u) (h : ContDiff ℝ ∞ (base + lift u))
    (α : List (Fin (n+1))) (c : ℝ) (v : Point n → E)
    (hv : MemLp v 2 (volume.restrict (Icc a b)))
    (eq : ∀ x, mixed (fun j : Fin (n+1) => (Pi.single j 1 : Point n)) α u x = c • v x) :
    Reg.smoothJet e a b (SimpleWave.Axes.origin e none) (spatial n) 0
      (base + lift u) h (α.map some) =
    Reg.smoothJet e a b (SimpleWave.Axes.origin e none) (spatial n) 0 base hb (α.map some)
      + c • cellRow a b v hv := by
  let o := SimpleWave.Axes.origin (e (n := n)) none
  let B := Reg.smoothJet e a b o (spatial n) 0 base hb (α.map some)
  apply Lp.ext
  filter_upwards [Reg.smoothJet_ae e a b o (spatial n) 0 _ h (α.map some),
    Lp.coeFn_add B (c • cellRow a b v hv),
    Reg.smoothJet_ae e a b o (spatial n) 0 base hb (α.map some),
    Lp.coeFn_smul c (cellRow a b v hv),cellRow_ae a b v hv] with z hz hsum hbase hmul hvz
  simp only [B,o] at hz hsum hbase
  rw [hz,hsum,Pi.add_apply,hbase,hmul,Pi.smul_apply,hvz,
    Reg.mixed_add_local e _ hb.contDiffAt (lift_smooth hu).contDiffAt,
    mixed_lift hu,lift_cell,eq]

theorem lifted_jet_tendsto (a b : Point n) (base : Space n → E) (hb : ContDiff ℝ ∞ base)
    (u : ℕ → Point n → E) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (h : ∀ i, ContDiff ℝ ∞ (base + lift (u i)))
    (α : List (Fin (n+1))) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1))
    (v : ℕ → Point n → E) (hv : ∀ i, MemLp (v i) 2 (volume.restrict (Icc a b)))
    (eq : ∀ i x, mixed (fun j : Fin (n+1) => (Pi.single j 1 : Point n)) α (u i) x =
      c i • v i x)
    (g : Point n → E) (hg : MemLp g 2 (volume.restrict (Icc a b)))
    (lim : Tendsto (fun i => ∫ x in Icc a b, ‖v i x - g x‖^2) atTop (𝓝 0)) :
    Tendsto (fun i => Reg.smoothJet e a b (SimpleWave.Axes.origin e none) (spatial n) 0
      (base + lift (u i)) (h i) (α.map some)) atTop
      (𝓝 (Reg.smoothJet e a b (SimpleWave.Axes.origin e none) (spatial n) 0 base hb (α.map some)
        + cellRow a b g hg)) := by
  have rows := hc.smul (cellRow_tendsto a b g hg v hv lim)
  rw [one_smul] at rows
  have total := rows.const_add
    (Reg.smoothJet e a b (SimpleWave.Axes.origin e none) (spatial n) 0 base hb (α.map some))
  exact total.congr' (Eventually.of_forall fun i =>
    (lifted_jet_eq a b base hb (u i) (hu i) (h i) α (c i) (v i) (hv i) (eq i)).symm)

end Cusp.Cartesian

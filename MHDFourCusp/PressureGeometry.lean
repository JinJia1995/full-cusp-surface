import MHDFourCusp.PressureTopEstimate
import GeoFlux

/-!
# The geometric part of the pressure energy

The geometric flux is formed after cancelling the apparent pole
from its normal component. Its time trace consists of the squares
of the spacing and two slope columns. Their contraction with the
pressure row recovers the actual spacing and slope derivatives.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box Dir partialD line along_line Flux diagonal totalDiv spaceDiv)
open Top (A c base dR dJ)
open Geometric (Gₐ Gᵢ Xa)
open scoped ContDiff

namespace Geometry

def variation (q : Chart) (x : Point) (j : Dir) : Geometric.Variation (Fin 2) State :=
  ⟨dJ q x j,dR q x j,fun i => partialD j (fun z => (c q z).Ri i) x,partialD j q.V x⟩

def current (q : Chart) (α : Word) : Flux := fun j x =>
  GeoFlux.flux (c q x) (A q x) (field q α x) j

def product (q : Chart) (α : Word) (x : Point) :=
  GeoFlux.source (c q x) (A q x) (field q α x) (source q α x)

def coefficient (q : Chart) (α : Word) (x : Point) :=
  GeoFlux.coefficients
    (GeoFlux.forms (c q x) (A q x) ((base q).curve (field q α) x) ((base q).S x))
    (c q x) (Geometry.variation q x) (field q α x)

theorem density (q : Chart) (α : Word) (x : Point) :
    let u := field q α x
    let v := c q x
    current q α .t x = A q x (Gₐ v u) (Gₐ v u) + ∑ i, A q x (Gᵢ v u i) (Gᵢ v u i) := rfl

theorem normal (q : Chart) (α : Word) (x : Point) :
    let u := field q α x
    let v := c q x
    current q α .a x = v.σ * current q α .t x +
      v.J * (∑ i, A q x (v.Y u i) (v.M (v.Y u i))) +
      v.J * A q x (Xa v u) (v.M (Xa v u)) :=
  GeoFlux.normal_flux _ _ _

end Geometry
open Geometry

variable {q : Chart} {x : Point}

namespace Smooth
variable (h : Smooth q x)
include h

theorem geo_labels (α : Word) :
    q.e.ℓ (Gₐ (c q x) (field q α x)) = -(field q α x).j ∧
    ∀ i, q.e.ℓ (Gᵢ (c q x) (field q α x) i) = -(field q α x).k i :=
  ⟨Geometric.recover_j (c q x) _ h.valid.base.normalized
    (fun i => (h.valid.slope i).1) (h.gauge_V α),
    fun i => Geometric.recover_k (c q x) _ i h.valid.base.normalized h.valid.base.residual
      (h.gauge_W α i)⟩

theorem geo_nonneg (α : Word) : 0 ≤ current q α .t x :=
  add_nonneg (ConeSpeed.metric_nonneg h.valid.ambient _)
    (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg h.valid.ambient _)

theorem geo_polar (i : Fin 2) : ContDiffAt ℝ 1 (fun z => (c q z).Ri i) x :=
  (((h.regular.smooth.Ri i).comp x h.packed).of_le (by simp))

theorem geo_realizes (α : Word) (j : Dir) :
    Geometric.Realizes ((base q).curve (field q α) x j) (c q x) (field q α x)
      (PressureEnergy.Graph.diff (field q α) x j) (Geometry.variation q x j) := by
  have hh := (h.frame.smooth (h.regular_column α)).realizes j
  exact ⟨hh.coeff,hh.data,(along_line (h.valid.J_D 0).diff j).hasDerivAt,
    (along_line (h.valid.R_D 0).diff j).hasDerivAt,
    fun i => (along_line ((h.geo_polar i).differentiableAt le_rfl) j).hasDerivAt,
    hh.dV,(along_line ((h.regular_column α).j.differentiableAt le_rfl) j).hasDerivAt,
    hh.dk,hh.dv,hh.dw⟩

theorem geo_frame (α : Word) :
    GeoFlux.Frame (c q x) ((base q).curve (field q α) x) (A q x) ((base q).S x) where
  center := (h.top_frame α).center
  symm := (h.top_frame α).symm
  normal := (h.top_frame α).normal
  transverse := (h.top_frame α).transverse
  diffA j := along_line (F := A q) (h.frame.A.differentiableAt le_rfl) j
  diffM := along_line (F := (base q).fields.M) (h.frame.M.differentiableAt le_rfl) .a
  diffσ := along_line (h.valid.σ_D 0).diff .a
  diffD i := along_line (F := (base q).fields.D i)
    ((h.frame.D i).differentiableAt le_rfl) (.y i)

private theorem geo_component (j : Dir) {v w : Point → State}
    (hv : ContDiffAt ℝ 1 v x) (hw : ContDiffAt ℝ 1 w x) :
    ContDiffAt ℝ 1 (fun z => GeoFlux.component (c q z) (A q z) (v z) (w z) j) x := by
  have ha := h.frame.A
  cases j with
  | t => exact (ha.clm_apply hv).clm_apply hv
  | a =>
    exact (h.frame.drift.mul ((ha.clm_apply hv).clm_apply hv)).add
      (h.frame.J.mul ((ha.clm_apply hw).clm_apply (h.frame.M.clm_apply hw)))
  | y i => exact (ha.clm_apply hv).clm_apply ((h.frame.D i).clm_apply hv)

theorem geo_current (α : Word) (j : Dir) : ContDiffAt ℝ 1 (current q α j) x := by
  have hv := h.regular_column α
  have hy := h.frame.Y hv
  have hx : ContDiffAt ℝ 1 (fun z => Xa (c q z) (field q α z)) x :=
    (h.frame.J.smul hv.dv).add (ContDiffAt.sum (s := Finset.univ)
      (f := fun i z => (field q α z).k i • (c q z).Ri i)
      (fun i _ => (hv.k i).smul (h.geo_polar i)))
  have ha : ContDiffAt ℝ 1 (fun z => Gₐ (c q z) (field q α z)) x :=
    (h.frame.J.smul hx).sub (hv.j.smul h.frame.R)
  have hi (i) : ContDiffAt ℝ 1 (fun z => Gᵢ (c q z) (field q α z) i) x :=
    (h.frame.J.smul (hy i)).sub ((hv.k i).smul h.frame.R)
  exact (h.geo_component j ha hx).add (ContDiffAt.sum (s := Finset.univ)
    (f := fun i z => GeoFlux.component (c q z) (A q z) (Gᵢ (c q z) (field q α z) i)
      ((c q z).Y (field q α z) i) j)
    (fun i _ => h.geo_component j (hi i) (hy i)))

theorem geo_balance (α : Word) :
    totalDiv (current q α) x = product q α x + coefficient q α x := by
  have he (j : Dir) :
      diagonal (current q α) j x =
        deriv (GeoFlux.totalFlux ((base q).curve (field q α) x) ((base q).S x) j) 0 :=
    (PressureEnergy.partial_eq ((h.geo_current α j).differentiableAt le_rfl) j).symm
  rw [totalDiv, spaceDiv, ← add_assoc, he, he]
  simp only [he]
  exact GeoFlux.total (h.raw α) h.valid.base.eigen (fun i => (h.valid.slope i).2)
    (field q α x) (Geometry.variation q x) ((base q).curve (field q α) x)
    (h.geo_realizes α) (A q x) ((base q).S x) (h.geo_frame α)
end Smooth

namespace Strip
variable {b : Box} {cut : ℝ → ℝ} (h : Strip b q cut)
include h

theorem geometric (α : Word) : b.RegularFlux (current q α) where
  smooth t ht z hz := (h.smooth t ht z hz).geo_current α
  periodic i z := by
    have hf := h.slab.periodic_frame i z
    have hu := h.slab.periodic_U i z
    have hw := h.periodic α i z
    simp only [current, Top.A, Top.c, PressureEnergy.Graph.c, Top.base,
      PressureEnergy.Solution.graph,hu,hf,hw]

theorem geometric_integrated (α : Word) :
    b.mass (current q α .t) b.stop =
      b.mass (current q α .t) b.start +
      b.volume (fun x => product q α x + coefficient q α x) + b.edge (current q α) := by
  rw [(h.geometric α).conservation]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le b.time]
  intro t ht
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  exact fun z hz => congrArg (b.weight z * ·) ((h.smooth t ht z hz).geo_balance α)

end Strip
end MHDFourCusp.MHD.PressureWord
end

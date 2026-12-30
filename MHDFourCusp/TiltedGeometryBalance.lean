import MHDFourCusp.TiltedGeometryFrozen

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy (Dir Col Flux Graph line along_line totalDiv)
open PressureRows (Chart D Axis dy db)
open Geometric (Gₐ Gᵢ Xa)
open Recovery.Product
open Divergence (dt)
open scoped ContDiff

def geometricColumnCurrent (q : Chart) (H : Point → Col) : Flux :=
  fun j x => GeoFlux.flux (c q x) (A q x) (H x) j

theorem geometricColumn_realizes (q : Chart) (H : Point → Col) (p : Point)
    (h : PressureWord.Smooth q p) (hH : (base q).Smooth H p) (j : Dir) :
    Geometric.Realizes ((base q).curve H p j) (c q p) (H p)
      (Graph.diff H p j) (Geometry.variation q p j) := by
  have hh := hH.realizes j
  exact ⟨hh.coeff,hh.data,(along_line (h.valid.J_D 0).diff j).hasDerivAt,
    (along_line (h.valid.R_D 0).diff j).hasDerivAt,
    fun i => (along_line ((h.geo_polar i).differentiableAt le_rfl) j).hasDerivAt,
    hh.dV,(along_line hH.j j).hasDerivAt,
    hh.dk,hh.dv,hh.dw⟩

theorem geometricColumn_diff (q : Chart) (H : Point → Col) (p : Point)
    (h : PressureWord.Smooth q p) (hH : (base q).Smooth H p) (j : Dir) :
    DifferentiableAt ℝ (geometricColumnCurrent q H j) p := by
  let A₀ := A q
  let c₀ := c q
  have hcomp (v w : Point → State) (hv : DifferentiableAt ℝ v p)
      (hw : DifferentiableAt ℝ w p) :
      DifferentiableAt ℝ (fun z => GeoFlux.component (c₀ z) (A₀ z) (v z) (w z) j) p := by
    have ha := h.frame.A.differentiableAt le_rfl
    cases j with
    | t => exact (ha.clm_apply hv).clm_apply hv
    | a =>
      exact ((h.frame.drift.differentiableAt le_rfl).mul ((ha.clm_apply hv).clm_apply hv)).add
        ((h.frame.J.differentiableAt le_rfl).mul ((ha.clm_apply hw).clm_apply
          ((h.frame.M.differentiableAt le_rfl).clm_apply hw)))
    | y i => exact (ha.clm_apply hv).clm_apply ((h.frame.D i |>.differentiableAt le_rfl).clm_apply hv)
  have hx : DifferentiableAt ℝ (fun z => Xa (c₀ z) (H z)) p :=
    ((h.frame.J.differentiableAt le_rfl).smul hH.dv).add
      (DifferentiableAt.sum (u := Finset.univ)
        (A := fun i z => (H z).k i • (c₀ z).Ri i)
        (fun i _ => (hH.k i).smul ((h.geo_polar i).differentiableAt le_rfl)))
  have hGa : DifferentiableAt ℝ (fun z => Gₐ (c₀ z) (H z)) p :=
    ((h.frame.J.differentiableAt le_rfl).smul hx).sub
      (hH.j.smul (h.frame.R.differentiableAt le_rfl))
  have hY (i : Axis) : DifferentiableAt ℝ (fun z => (c₀ z).Y (H z) i) p := hH.Y i
  have hGi (i : Axis) : DifferentiableAt ℝ (fun z => Gᵢ (c₀ z) (H z) i) p :=
    ((h.frame.J.differentiableAt le_rfl).smul (hY i)).sub
      ((hH.k i).smul (h.frame.R.differentiableAt le_rfl))
  exact (hcomp _ _ hGa hx).add (DifferentiableAt.sum (u := Finset.univ)
    (A := fun i z => GeoFlux.component (c₀ z) (A₀ z) (Gᵢ (c₀ z) (H z) i)
      ((c₀ z).Y (H z) i) j)
    (fun i _ => hcomp _ _ (hGi i) (hY i)))

def geometricCurlWork (q : Chart) (H : Point → Col) (p : Point) : ℝ :=
  let c₀ := c q p
  let X := Graph.diff H p
  2 * A q p (Gₐ c₀ (H p)) (∑ i, normalCurl X i • c₀.C i c₀.R) +
    ∑ i, 2 * A q p (Gᵢ c₀ (H p) i) (testedCurlB q p (normalCurl X) (transverseCurlK X) i)

/-- The geometric balance for an arbitrary physical representation of a
pressure word. The only new terms are the two displayed physical curls. -/
theorem geometricColumn_balance (q : Chart) (H : Point → Col) (p : Point)
    (h : PressureWord.Smooth q p) (hH : (base q).Smooth H p) :
    let c₀ := c q p
    let δ := Geometry.variation q p
    let b := (base q).curve H p
    let S := (base q).S p
    let X := Graph.diff H p
    totalDiv (geometricColumnCurrent q H) p =
      GeoFlux.source c₀ (A q p) (H p) (StripNorm.rowError c₀ X) +
        GeoFlux.coefficients (GeoFlux.forms c₀ (A q p) b S) c₀ δ (H p) +
        geometricCurlWork q H p := by
  intro c₀ δ b S X
  let u := H p
  let A₀ := A q p
  let hb := geometricColumn_realizes q H p h hH
  have hf₀ := h.geo_frame []
  have hf : GeoFlux.Frame c₀ b A₀ S :=
    ⟨hf₀.center,hf₀.symm,hf₀.normal,hf₀.transverse,hf₀.diffA,hf₀.diffM,hf₀.diffσ,hf₀.diffD⟩
  have hR : c₀.M c₀.R = 0 := h.valid.base.eigen
  have hRi (i : Axis) : c₀.M (c₀.Ri i) = c₀.C i c₀.R := (h.valid.slope i).2
  have hC (ν : Dir) : (b ν).coeff 0 = c₀ := (hb ν).coeff
  have hD (ν : Dir) : (b ν).data 0 = u := (hb ν).data
  have hGa := GeoFlux.component_rule hf hR (fun ν => (hb ν).coeff) (hb .a).dJ
    (GeoBounds.spacing c₀ δ u) (fun ν => Xa c₀ (X ν)) (fun ν => (X ν).j)
    (fun ν s => Gₐ ((b ν).coeff s) ((b ν).data s))
    (fun ν s => Xa ((b ν).coeff s) ((b ν).data s))
    (fun ν => by dsimp only; rw [hC ν,hD ν] <;> rfl)
    (by dsimp only; rw [hC .a,hD .a] <;> rfl)
    (fun ν => (hb ν).derivGa) (hb .a).derivXa
  have hGi (i : Axis) := GeoFlux.component_rule hf hR (fun ν => (hb ν).coeff) (hb .a).dJ
    (GeoBounds.slope c₀ δ u i) (fun ν => c₀.Y (X ν) i) (fun ν => (X ν).k i)
    (fun ν s => Gᵢ ((b ν).coeff s) ((b ν).data s) i)
    (fun ν s => ((b ν).coeff s).Y ((b ν).data s) i)
    (fun ν => by dsimp only; rw [hC ν,hD ν] <;> rfl)
    (by dsimp only; rw [hC .a,hD .a] <;> rfl)
    (fun ν => by rw [GeoBounds.slope_T]; exact (hb ν).derivGi i) (GeoFlux.slope_X_deriv hb i)
  have hj (j : Dir) :
      PressureEnergy.diagonal (geometricColumnCurrent q H) j p =
        deriv (GeoFlux.totalFlux b S j) 0 :=
    (PressureEnergy.partial_eq (geometricColumn_diff q H p h hH j) j).symm
  rw [totalDiv, PressureEnergy.spaceDiv, ← add_assoc, hj, hj]
  simp only [hj]
  change ColumnFlux.divergence (fun ν s => GeoFlux.spacingFlux b S ν s +
    ∑ i, GeoFlux.slopeFlux b S i ν s) = _
  rw [ColumnFlux.divergence_sum (GeoFlux.spacingFlux b S) (GeoFlux.slopeFlux b S)
    hGa.1 (fun i => (hGi i).1)]
  simp only [GeoFlux.spacingFlux,GeoFlux.slopeFlux,hGa.2, fun i => (hGi i).2,
    geometric_spacing_with_curl c₀ X hRi,
    fun i => geometric_slope_with_curl q p X h.valid i]
  have hGa₀ : (GeoBounds.spacing c₀ δ u).H c₀ = Gₐ c₀ u := rfl
  have hGi₀ (i : Axis) : (GeoBounds.slope c₀ δ u i).H c₀ = Gᵢ c₀ u i := rfl
  simp only [hGa₀,hGi₀]
  dsimp only [geometricCurlWork,GeoFlux.source,GeoFlux.coefficients,c₀,X, δ, b, S, u,A₀]
  simp_rw [geometric_slope_with_curl q p (Graph.diff H p) h.valid]
  simp only [map_add, mul_add, Finset.sum_add_distrib]
  ring

def affineGeometricCurrent (q : Chart) (H : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) : Flux
  | .t => fun x => geometricColumnCurrent q H .t (affineClock t d₀ g x) -
      ∑ i : Axis, (t x * D (dy i) g x) * geometricColumnCurrent q H (.y i) (affineClock t d₀ g x)
  | .a => fun x => g x * geometricColumnCurrent q H .a (affineClock t d₀ g x)
  | .y i => fun x => g x * geometricColumnCurrent q H (.y i) (affineClock t d₀ g x)

/-- In the tilted geometry balance the current and both curl errors use
the very same pulled word as the signed state balance. -/
theorem entrance_geometric_divergence (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0) (hgb : D db g x = 0)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hH : (base q).Smooth (entranceWordColumn q t d₀ g α) (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let H := entranceWordColumn q t d₀ g α
    let c₀ := c q p
    let δ := Geometry.variation q p
    let b := (base q).curve H p
    let S := (base q).S p
    let X := Graph.diff H p
    totalDiv (affineGeometricCurrent q H t d₀ g) x =
      g x * (GeoFlux.source c₀ (A q p) (H p) (StripNorm.rowError c₀ X) +
        GeoFlux.coefficients (GeoFlux.forms c₀ (A q p) b S) c₀ δ (H p) +
        geometricCurlWork q H p) := by
  intro p H c₀ δ b S X
  have hd := actual_entrance_clock_divergence t db d₀ g x (geometricColumnCurrent q H .t)
    (geometricColumnCurrent q H .a) (fun i => geometricColumnCurrent q H (.y i)) ht hb hy
    hg h0 hgb (geometricColumn_diff q H p h hH .t)
    (geometricColumn_diff q H p h hH .a) (fun i => geometricColumn_diff q H p h hH (.y i))
  have hdiv : totalDiv (affineGeometricCurrent q H t d₀ g) x =
      g x * totalDiv (geometricColumnCurrent q H) p := by
    simpa only [totalDiv, PressureEnergy.spaceDiv, PressureEnergy.diagonal,
      PressureEnergy.vec, dt, db, dy, Divergence.dx, D, affineGeometricCurrent, add_assoc] using hd
  rw [hdiv,geometricColumn_balance q H p h hH]


end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.geometricColumn_balance

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_geometric_divergence

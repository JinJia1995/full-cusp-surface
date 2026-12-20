import Coupling
import ColumnFlux
import Sources
import Balances

/-!
# Construction of the last-order balance from differentiated equations

A jet describes one index at one point. Spatial derivatives of fluxes retain
their sign. In particular the integral of the remainder can use boundary
cancellation, without a pointwise estimate for those derivatives.
-/
namespace Cusp.TopTest
open Column Corrected Coupling LocalEnergy MeasureTheory Spatial
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- All column values and coordinate curves are shared between the tested
equation and the flux calculation. The cutoff depends only on space.
The geometric contribution is supplied as a density and its time rate. -/
structure Jet (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] where
  c : Coeff ι E
  u : Data ι E
  x : Dir ι → Data ι E
  e : Errors ι E
  δ : Dir ι → Change ι E
  b : Dir ι → Curve ι E
  dR : Dir ι → E
  dJ : Dir ι → ℝ
  A : Form E
  S : Dir ι → ℝ → Form E
  p : ℕ
  L : Pieces ι E
  F : Pieces ι E
  χ : ℝ
  geo : ℝ
  geoRate : ℝ
  raw : Raw c x e
  positive : 0 < c.J
  kernel : c.M c.R = 0
  polar : ∀ i, c.M (c.Ri i) = c.C i c.R
  curves : ∀ ν, (b ν).Realizes c u (x ν) (δ ν)
  derivR : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).R) (dR ν) 0
  derivJ : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).J) (dJ ν) 0
  normR : c.ℓ c.R = 1
  normV : c.ℓ c.V = 0
  normW : ∀ i, c.ℓ (u.w i) = 0
  split : Split e u p (dJ .t) L F
  frame : ColumnFlux.Frame c b A S
  pos : ∀ v, 0 ≤ A v v
  geoPos : 0 ≤ geo

namespace Jet
variable (j : Jet ι E)

def z2 := j.χ^2 * j.A (j.c.Z j.u) (j.c.Z j.u)

def s2 := j.χ^2 * square j.A (j.c.Z j.u) (B j.c j.u)

def flux := ColumnFlux.totalFlux j.b j.S

def value := j.χ^2 * j.flux .t 0 + j.geo

def rate := j.χ^2 * deriv (j.flux .t) 0 + j.geoRate

def remaining := mixed j.A j.c j.u j.p (j.dJ .t) +
  test j.A j.c j.u (imageZ j.c j.F) (imageB j.c j.F) +
  test j.A j.c j.u (roughZ j.c j.e) (roughB j.c j.e)

def rest := j.χ^2 * (j.remaining - (deriv (j.flux .a) 0 +
  ∑ i, deriv (j.flux (.y i)) 0)) + j.geoRate

def lz := localZ j.c j.u j.δ j.L

def lb := localB j.c j.u (bracket j.c (fun ν => (j.δ ν).V) j.dR j.dJ) j.L

theorem density : j.value = j.c.J * j.s2 + j.geo := by
  simp only [value, flux, ColumnFlux.density, Curve.Z, Bcurve, j.frame.center,
    (j.curves .t).coeff, (j.curves .t).data, s2, square]
  rw [mul_left_comm (j.χ^2) j.c.J]

theorem bounds : 0 ≤ j.z2 ∧ j.z2 ≤ j.s2 ∧ j.c.J * j.s2 ≤ j.value := by
  refine ⟨mul_nonneg (sq_nonneg _) (j.pos _),?_,?_⟩
  · exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => j.pos _))) (sq_nonneg _)
  · rw [j.density]
    exact le_add_of_nonneg_right j.geoPos

set_option maxHeartbeats 500000 in
/-- The signed pointwise identity. In the term multiplied by p the square
of Z is exactly the one in the density. -/
theorem identity :
    j.rate = 2 * (j.p : ℝ) * (-j.dJ .t) * j.z2 +
      j.χ^2 * (test j.A j.c j.u j.lz j.lb +
        (ColumnFlux.defect j.b j.S (j.c.Z j.u) +
          ∑ i, ColumnFlux.defect j.b j.S (B j.c j.u i))) + j.rest := by
  have h := ColumnFlux.total j.positive j.u j.x j.δ j.b j.curves j.dR j.dJ
    j.derivR j.derivJ j.A j.S j.frame
  rw [tested j.raw j.positive j.kernel j.polar j.u j.δ j.b j.curves j.dR j.dJ
    j.derivR j.derivJ j.normR j.normV j.normW j.p j.L j.F j.split j.A] at h
  change deriv (j.flux .t) 0 + deriv (j.flux .a) 0 +
    (∑ i, deriv (j.flux (.y i)) 0) = _ at h
  rw [add_assoc, ← eq_sub_iff_add_eq] at h
  unfold rate
  rw [h]
  unfold z2 rest remaining lz lb
  ring

/-- Only the two order-independent coefficient bounds are used in the
local contribution. The mixed term is still in the signed remainder. -/
theorem local_bound {CB CD : ℝ} (hc : 0 < CB)
    (hl : square j.A j.lz j.lb ≤ CB^2 * square j.A (j.c.Z j.u) (B j.c j.u))
    (hd : ∀ v, |ColumnFlux.defect j.b j.S v| ≤ CD * j.A v v) :
    j.rate ≤ 2*(j.p : ℝ)*(-j.dJ .t)*j.z2 + (2*CB+CD)*j.s2 + j.rest := by
  have hu := test_bound j.A j.frame.symm j.pos j.c j.u j.lz j.lb hc hl
  have hv := defect_bound j.A _ hd (j.c.Z j.u) (B j.c j.u)
  rw [j.identity]
  have bound := add_le_add ((le_abs_self _).trans hu) ((le_abs_self _).trans hv)
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg j.χ)).trans_eq (by unfold s2; ring)

end Jet

variable {Ω α : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {a b t : ℝ}
  {m : Measure Ω} {S : Finset α} {β : α → ℝ} {p : α → ℕ} {f : α → Density Ω a b}
  {J D : Ω → ℝ} {r F ε CB CD A : ℝ}

set_option maxHeartbeats 500000 in
/-- Combine the local identity with the two integrated mixed estimates.
The common coefficient 2 CB + CD is fixed before summing over indices.
Only the integrable remainder constant A uses the number of indices. -/
def toUpper (v : α → Ω → Jet ι E)
    (hJ : ∀ i ∈ S, ∀ z, (v i z).c.J = J z)
    (hD : ∀ i ∈ S, ∀ z, (v i z).dJ .t = D z)
    (hp : ∀ i ∈ S, ∀ z, (v i z).p = p i)
    (he : ∀ i ∈ S, ∀ z, (f i).val t z = (v i z).value)
    (hf : ∀ i ∈ S, ∀ z, (f i).rate t z = (v i z).rate)
    (hc : 0 < CB)
    (hl : ∀ i ∈ S, ∀ z, let j := v i z;
      square j.A j.lz j.lb ≤ CB^2 * square j.A (j.c.Z j.u) (B j.c j.u))
    (hd : ∀ i ∈ S, ∀ z, ∀ w, |ColumnFlux.defect (v i z).b (v i z).S w| ≤
      CD * (v i z).A w w)
    (pair : ∀ i, Sources.Pairings m J (p i) r F)
    (other : α → Ω → ℝ) (C K : α → ℝ)
    (hm : 0 < r) (h1 : r ≤ 1) (hle : ∀ᵐ z ∂m, r ≤ J z)
    (hC : ∀ i ∈ S, 0 ≤ C i)
    (ir : ∀ i ∈ S, Integrable (fun z => (v i z).rest) m)
    (io : ∀ i ∈ S, Integrable (other i) m)
    (bound : ∀ i ∈ S, ∀ᵐ z ∂m, r ^ (2*β i)*(v i z).rest ≤
      C i*((p i:ℝ)*|(pair i).Z z * (pair i).Y z| + |(pair i).U z * (pair i).V z|) +
        other i z)
    (balance : ∀ i ∈ S, (∫ z, other i z ∂m) ≤ K i * (r ^ (-4/5:ℝ)*F^2 + ε^2))
    (hA : ∑ i ∈ S, (C i*((p i:ℝ)+1)+K i) ≤ A) :
    Balances.Upper m S β (fun i => (p i : ℝ)) f J D t r (2*CB+CD)
      (A*(r ^ (-4/5:ℝ)*F^2 + ε^2)) where
  z2 := fun i z => (v i z).z2
  s2 := fun i z => (v i z).s2
  rest := fun i z => (v i z).rest
  zpos := fun i _ z => (v i z).bounds.1
  state := fun i _ z => (v i z).bounds.2.1
  density := by
    intro i hi z
    rw [he i hi z, ← hJ i hi z]
    exact (v i z).bounds.2.2
  local_bound := by
    intro i hi z
    rw [hf i hi z, ← hp i hi z, ← hD i hi z]
    exact (v i z).local_bound hc (hl i hi z) (hd i hi z)
  integrable := ir
  total := Sources.total S β p pair (R := fun i z => (v i z).rest) hm h1 hle
    hC ir io bound balance hA

end
end Cusp.TopTest

import GeoBounds
import ColumnFlux

/-!
# Signed flux identity for the geometric columns

For H = J X − b R the normal part of the flux is J A(X, M X).
Differentiate this expression before pairing the equations. Its data
derivative combines with the ordinary time, drift and transverse terms
to give the frozen source. The coefficient derivatives give exactly
the signed remainder estimated in GeoBounds.
-/

namespace Cusp.GeoFlux

open Column Column.Dir Geometric GeoBounds
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def right (A : Form E) (M : E →L[ℝ] E) : Form E :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip M).comp A

theorem right_apply (A : Form E) (M : E →L[ℝ] E) (v w : E) :
    right A M v w = A v (M w) := rfl

theorem right_diff {A : ℝ → Form E} {M : ℝ → E →L[ℝ] E}
    (ha : DifferentiableAt ℝ A 0) (hm : DifferentiableAt ℝ M 0) :
    DifferentiableAt ℝ (fun s => right (A s) (M s)) 0 := by
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip
  have hd := ContinuousLinearMap.differentiableAt (𝕜 := ℝ) (E := E →L[ℝ] E)
    (F := (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) (x := M 0) L
  have hL : DifferentiableAt ℝ (fun s => L (M s)) 0 :=
    hd.comp 0 hm
  exact DifferentiableAt.clm_comp (c := fun s => L (M s)) (d := A) hL ha

def regular (c : Coeff ι E) (A : Form E) : Dir ι → Form E
  | t => A
  | a => c.σ • A
  | y i => right A (c.D i)

def regularCurve (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E)
    (ν : Dir ι) (s : ℝ) := regular ((b ν).coeff s) (S ν s) ν

def normalCurve (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E) (s : ℝ) :=
  right (S a s) ((b a).coeff s).M

/-- All form derivatives are taken along the same coordinate curves
as the derivatives of the data and the primitive coefficients. -/
def forms (c : Coeff ι E) (A : Form E) (b : Dir ι → Curve ι E)
    (S : Dir ι → ℝ → Form E) : Forms ι E where
  A := regular c A
  dA ν := deriv (regularCurve b S ν) 0
  S := right A c.M
  dS := deriv (normalCurve b S) 0

structure Frame (c : Coeff ι E) (b : Dir ι → Curve ι E) (A : Form E)
    (S : Dir ι → ℝ → Form E) : Prop where
  center : ∀ ν, S ν 0 = A
  symm : ∀ v w, A v w = A w v
  normal : ∀ v w, A v (c.M w) = A w (c.M v)
  transverse : ∀ i v w, A v (c.D i w) = A w (c.D i v)
  diffA : ∀ ν, DifferentiableAt ℝ (S ν) 0
  diffM : DifferentiableAt ℝ (fun s => ((b a).coeff s).M) 0
  diffσ : DifferentiableAt ℝ (fun s => ((b a).coeff s).σ) 0
  diffD : ∀ i, DifferentiableAt ℝ (fun s => ((b (y i)).coeff s).D i) 0

variable {c : Coeff ι E} {b : Dir ι → Curve ι E} {A : Form E}
  {S : Dir ι → ℝ → Form E}

theorem Frame.symmetric (hf : Frame c b A S) (ν : Dir ι) (v w : E) :
    regular c A ν v w = regular c A ν w v := by
  cases ν with
  | t => exact hf.symm v w
  | a => simp only [regular, ContinuousLinearMap.smul_apply, hf.symm v w]
  | y i => exact hf.transverse i v w

theorem Frame.diff (hf : Frame c b A S) (ν : Dir ι) :
    DifferentiableAt ℝ (regularCurve b S ν) 0 := by
  cases ν with
  | t => exact hf.diffA t
  | a =>
    change DifferentiableAt ℝ (fun s => ((b a).coeff s).σ • S a s) 0
    exact DifferentiableAt.smul (𝕜 := ℝ) (𝕜' := ℝ) (F := Form E)
      (c := fun s => ((b a).coeff s).σ) (f := S a) hf.diffσ (hf.diffA a)
  | y i => exact right_diff (hf.diffA _) (hf.diffD i)

theorem Frame.normal_diff (hf : Frame c b A S) :
    DifferentiableAt ℝ (normalCurve b S) 0 :=
  right_diff (hf.diffA a) hf.diffM

/-- A flux for one column H = J X − b R, with the normal contribution
already reduced by the kernel identity. -/
def component (c : Coeff ι E) (A : Form E) (H X : E) : Dir ι → ℝ
  | t => regular c A t H H
  | a => regular c A a H H + c.J * right A c.M X X
  | y i => regular c A (y i) H H

def componentCurve (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E)
    (H X : Dir ι → ℝ → E) (ν : Dir ι) (s : ℝ) :=
  component ((b ν).coeff s) (S ν s) (H ν s) (X ν s) ν

theorem split_quadratic (P dP : Form E) (v w T : E) (hs : ∀ x y, P x y = P y x) :
    quadratic P dP v (w + T) = 2 * P v w + quadratic P dP v T := by
  simp only [quadratic, map_add, ContinuousLinearMap.add_apply, hs w v]
  ring

/-- Differentiating the reduced normal flux restores the pair with H
because the part proportional to R is killed by M. -/
theorem split_normal (hf : Frame c b A S) (hr : c.M c.R = 0)
    (z : Piece ι E) (v : E) (j : ℝ) (dP : Form E) :
    GeoBounds.normal (right A c.M) dP z.X (v + z.dX a) c.J j =
      2 * A (z.H c) (c.M v) + GeoBounds.normal (right A c.M) dP z.X (z.dX a) c.J j := by
  have hz : A c.R (c.M v) = 0 := by rw [hf.normal, hr, map_zero]
  rw [GeoBounds.normal, split_quadratic _ _ _ _ _ hf.normal, GeoBounds.normal]
  simp only [right_apply, Piece.H, Flux.geometric, map_sub, map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hz]
  ring

variable [Fintype ι]

/-- Hold the coefficients fixed in H, then put the M derivative of X
back into the transport operator. This uses neither J⁻¹ nor positivity. -/
theorem frozen_eq (c : Coeff ι E) (X : Dir ι → E) (k : Dir ι → ℝ) :
    frozen c X k =
      tangent c (fun ν => Flux.geometric c.R (X ν) c.J (k ν)) + c.M (X a) := by
  have hx := c.D₀_C (fun ν => Flux.geometric c.R (X ν) c.J (k ν))
  have hd : c.D₀ (fun ν => Flux.geometric c.R (X ν) c.J (k ν)) =
      c.J • c.D₀ X - c.D₀ k • c.R := by
    unfold Flux.geometric
    rw [c.D₀_sub (fun ν => c.J • X ν) (fun ν => k ν • c.R), c.D₀_mul, c.D₀_smul]
  rw [tangent, ← hx, hd, frozen, Coeff.JL, ← c.D₀_C X]
  simp only [Flux.geometric, map_sub, map_smul, Finset.sum_sub_distrib,
    ← Finset.smul_sum, smul_add]
  abel

theorem regular_sum (c : Coeff ι E) (A : Form E) (v : E) (h : Dir ι → E) :
    2 * regular c A t v (h t) + 2 * regular c A a v (h a) +
      (∑ i, 2 * regular c A (y i) v (h (y i))) = 2 * A v (tangent c h) := by
  simp only [regular, tangent, Coeff.along, right_apply, ContinuousLinearMap.smul_apply,
    map_add, map_smul, smul_eq_mul, map_sum, mul_add, Finset.mul_sum]

def flux (c : Coeff ι E) (A : Form E) (u : Data ι E) (ν : Dir ι) : ℝ :=
  component c A (Gₐ c u) (Xa c u) ν + ∑ i, component c A (Gᵢ c u i) (c.Y u i) ν

def totalFlux (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E) (ν : Dir ι) (s : ℝ) :=
  flux ((b ν).coeff s) (S ν s) ((b ν).data s) ν

theorem density (c : Coeff ι E) (A : Form E) (u : Data ι E) :
    flux c A u t = A (Gₐ c u) (Gₐ c u) + ∑ i, A (Gᵢ c u i) (Gᵢ c u i) := rfl

theorem normal_flux (c : Coeff ι E) (A : Form E) (u : Data ι E) :
    flux c A u a = c.σ * (A (Gₐ c u) (Gₐ c u) + ∑ i, A (Gᵢ c u i) (Gᵢ c u i)) +
      c.J * (∑ i, A (c.Y u i) (c.M (c.Y u i))) + c.J * A (Xa c u) (c.M (Xa c u)) := by
  simp only [flux, component, regular, right_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  abel

theorem transverse_flux (c : Coeff ι E) (A : Form E) (u : Data ι E) (j : ι) :
    flux c A u (y j) = A (Gₐ c u) (c.D j (Gₐ c u)) +
      ∑ i, A (Gᵢ c u i) (c.D j (Gᵢ c u i)) := rfl

def source (c : Coeff ι E) (A : Form E) (u : Data ι E) (e : Errors ι E) : ℝ :=
  2 * A (Gₐ c u) (c.J • e.v - e.j • c.R + c.J • (∑ i, e.k i • c.Ri i)) +
    ∑ i, 2 * A (Gᵢ c u i) (c.J • e.w i - e.k i • (c.R + c.J • c.V) + c.M (e.compat i))

def coefficients (f : Forms ι E) (c : Coeff ι E) (δ : Dir ι → Variation ι E)
    (u : Data ι E) : ℝ :=
  remainder f c δ (spacing c δ u) + ∑ i, remainder f c δ (slope c δ u i)

variable {δ : Dir ι → Variation ι E} {u : Data ι E} {x : Dir ι → Data ι E}
    {e : Errors ι E}

set_option maxHeartbeats 1000000 in
/-- Differentiate one full geometric flux. H and X are the actual
curves. The entries v and k describe the variations of X and b with
coefficients frozen. -/
theorem component_rule (hf : Frame c b A S) (hr : c.M c.R = 0)
    (hc : ∀ ν, (b ν).coeff 0 = c)
    (hj : HasDerivAt (fun s => ((b a).coeff s).J) (δ a).J 0)
    (z : Piece ι E) (v : Dir ι → E) (k : Dir ι → ℝ) (H X : Dir ι → ℝ → E)
    (hh : ∀ ν, H ν 0 = z.H c) (hx : X a 0 = z.X)
    (dh : ∀ ν, HasDerivAt (H ν) (Flux.geometric c.R (v ν) c.J (k ν) + z.T c δ ν) 0)
    (dx : HasDerivAt (X a) (v a + z.dX a) 0) :
    (∀ ν, DifferentiableAt ℝ (componentCurve b S H X ν) 0) ∧
    ColumnFlux.divergence (componentCurve b S H X) =
      2 * A (z.H c) (frozen c v k) + remainder (forms c A b S) c δ z := by
  let f := forms c A b S
  let W := fun ν => Flux.geometric c.R (v ν) c.J (k ν)
  let L := fun ν => 2 * regular c A ν (z.H c) (W ν) +
    quadratic (f.A ν) (f.dA ν) (z.H c) (z.T c δ ν)
  let N := 2 * A (z.H c) (c.M (v a)) +
    GeoBounds.normal f.S f.dS z.X (z.dX a) c.J (δ a).J
  have h₁ (ν : Dir ι) :
      HasDerivAt (fun s => regularCurve b S ν s (H ν s) (H ν s)) (L ν) 0 := by
    have ha := DifferentiableAt.hasDerivAt (f := regularCurve b S ν) (hf.diff ν)
    have hd := quadratic_deriv (A := regularCurve b S ν) (H := H ν) ha (dh ν)
    have he : regularCurve b S ν 0 = regular c A ν := by
      rw [regularCurve, hc, hf.center]
    rw [he, hh, split_quadratic _ _ _ _ _ (hf.symmetric ν)] at hd
    exact hd
  have h₂ : HasDerivAt (fun s => ((b a).coeff s).J * normalCurve b S s (X a s) (X a s))
      N 0 := by
    have hs := DifferentiableAt.hasDerivAt (f := normalCurve b S) hf.normal_diff
    have hd := normal_derivative (S := normalCurve b S) (X := X a)
      (J := fun s => ((b a).coeff s).J) hs dx hj
    have he : normalCurve b S 0 = right A c.M := by rw [normalCurve, hf.center, hc]
    simp only [he, hx, hc] at hd
    rw [split_normal hf hr z (v a)] at hd
    exact hd
  have ht : HasDerivAt (componentCurve b S H X t) (L t) 0 := h₁ t
  have ha : HasDerivAt (componentCurve b S H X a) (L a + N) 0 := (h₁ a).add h₂
  have hy (i : ι) : HasDerivAt (componentCurve b S H X (y i)) (L (y i)) 0 := h₁ _
  constructor
  · rintro (_ | _ | i)
    · exact ht.differentiableAt
    · exact ha.differentiableAt
    · exact (hy i).differentiableAt
  · rw [ColumnFlux.divergence, ht.deriv, ha.deriv, frozen_eq, map_add, mul_add,
      ← regular_sum]
    simp only [fun i => (hy i).deriv, L, N, W, remainder, f, Finset.sum_add_distrib]
    abel

def spacingFlux (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E) :=
  componentCurve b S (fun ν s => Gₐ ((b ν).coeff s) ((b ν).data s))
    (fun ν s => Xa ((b ν).coeff s) ((b ν).data s))

def slopeFlux (b : Dir ι → Curve ι E) (S : Dir ι → ℝ → Form E) (i : ι) :=
  componentCurve b S (fun ν s => Gᵢ ((b ν).coeff s) ((b ν).data s) i)
    (fun ν s => ((b ν).coeff s).Y ((b ν).data s) i)

theorem spacing_rule (h : Raw c x e) (hR : c.M c.R = 0)
    (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (hb : ∀ ν, Geometric.Realizes (b ν) c u (x ν) (δ ν)) (hf : Frame c b A S) :
    (∀ ν, DifferentiableAt ℝ (spacingFlux b S ν) 0) ∧
    ColumnFlux.divergence (spacingFlux b S) =
      2 * A (Gₐ c u) (c.J • e.v - e.j • c.R + c.J • ∑ i, e.k i • c.Ri i) +
        remainder (forms c A b S) c δ (spacing c δ u) := by
  have ht := component_rule hf hR (fun ν => (hb ν).coeff) (hb a).dJ
    (spacing c δ u) (fun ν => Xa c (x ν)) (fun ν => (x ν).j)
    (fun ν s => Gₐ ((b ν).coeff s) ((b ν).data s))
    (fun ν s => Xa ((b ν).coeff s) ((b ν).data s))
    (fun ν => by simp only [(hb ν).coeff, (hb ν).data]; rfl)
    (by simp only [(hb a).coeff, (hb a).data]; rfl)
    (fun ν => (hb ν).derivGa) (hb a).derivXa
  rw [frozen_a h hRi] at ht
  exact ht

omit [Fintype ι] in
theorem slope_X_deriv (hb : ∀ ν, Geometric.Realizes (b ν) c u (x ν) (δ ν)) (i : ι) :
    HasDerivAt (fun s => ((b a).coeff s).Y ((b a).data s) i)
      (c.Y (x a) i + (slope c δ u i).dX a) 0 := by
  have hd := ((hb a).dw i).sub (((hb a).dk i).smul (hb a).dV)
  rw [(hb a).coeff, (hb a).data] at hd
  convert hd using 1
  simp only [GeoBounds.slope, Coeff.Y]
  abel

theorem slope_rule (h : Raw c x e) (hR : c.M c.R = 0)
    (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (hb : ∀ ν, Geometric.Realizes (b ν) c u (x ν) (δ ν)) (hf : Frame c b A S)
    (i : ι) :
    (∀ ν, DifferentiableAt ℝ (slopeFlux b S i ν) 0) ∧
    ColumnFlux.divergence (slopeFlux b S i) =
      2 * A (Gᵢ c u i) (c.J • e.w i - e.k i • (c.R + c.J • c.V) + c.M (e.compat i)) +
        remainder (forms c A b S) c δ (slope c δ u i) := by
  have ht := component_rule hf hR (fun ν => (hb ν).coeff) (hb a).dJ
    (slope c δ u i) (fun ν => c.Y (x ν) i) (fun ν => (x ν).k i)
    (fun ν s => Gᵢ ((b ν).coeff s) ((b ν).data s) i)
    (fun ν s => ((b ν).coeff s).Y ((b ν).data s) i)
    (fun ν => by simp only [(hb ν).coeff, (hb ν).data]; rfl)
    (by simp only [(hb a).coeff, (hb a).data]; rfl)
    (fun ν => by rw [slope_T]; exact (hb ν).derivGi i) (slope_X_deriv hb i)
  rw [frozen_i h hRi i] at ht
  exact ht

/-- The time derivative of the geometric density plus the normal and
transverse divergences equals the two source pairings and the signed
coefficient remainder. No assumption on the sign of J is used. -/
theorem total (h : Raw c x e) (hR : c.M c.R = 0)
    (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (u : Data ι E) (δ : Dir ι → Variation ι E) (b : Dir ι → Curve ι E)
    (hb : ∀ ν, Geometric.Realizes (b ν) c u (x ν) (δ ν))
    (A : Form E) (S : Dir ι → ℝ → Form E) (hf : Frame c b A S) :
    ColumnFlux.divergence (totalFlux b S) = source c A u e + coefficients (forms c A b S) c δ u := by
  have ha := spacing_rule h hR hRi hb hf
  have hi := slope_rule h hR hRi hb hf
  change ColumnFlux.divergence (fun ν s => spacingFlux b S ν s + ∑ i, slopeFlux b S i ν s) = _
  rw [ColumnFlux.divergence_sum (spacingFlux b S) (slopeFlux b S) ha.1 (fun i => (hi i).1), ha.2]
  simp only [fun i => (hi i).2, Finset.sum_add_distrib, source, coefficients]
  abel

end
end Cusp.GeoFlux

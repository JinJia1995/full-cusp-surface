import Column

/-!
# The geometric columns in Section 5

The spacing and slope equations use the same pair of inputs X and b.
In both cases the column is J X − b R. We first remove the common
factor J from the normal symbol using M R = 0. This gives a formula for
the frozen operator and for the normal flux that also makes sense at J = 0.
-/

namespace Cusp.Geometric

open Cusp.Column Cusp.Column.Dir

noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (c : Coeff ι E)

/-- The slope column needs the transverse derivative at fixed physical x. -/
def Gᵢ (u : Data ι E) (i : ι) : E := Flux.geometric c.R (c.Y u i) c.J (u.k i)

theorem slope_form (u : Data ι E) (i : ι) :
    Gᵢ c u i = c.J • u.w i - u.k i • (c.R + c.J • c.V) := by
  rw [Gᵢ, Flux.geometric, Coeff.Y, smul_sub, smul_add, smul_comm c.J (u.k i)]
  abel

theorem recover_k (u : Data ι E) (i : ι) (hR : c.ℓ c.R = 1)
    (hV : c.ℓ c.V = 0) (hw : c.ℓ (u.w i) = 0) :
    c.ℓ (Gᵢ c u i) = -u.k i := by
  simp [slope_form, hR, hV, hw]

variable [Fintype ι]

/-- The slope term cancels the transverse derivatives of j in the spacing row. -/
def Xa (u : Data ι E) : E := c.J • u.v + ∑ i, u.k i • c.Ri i

def Gₐ (u : Data ι E) : E := Flux.geometric c.R (Xa c u) c.J u.j

theorem spacing_form (u : Data ι E) :
    Gₐ c u = c.J ^ 2 • u.v + c.J • (∑ i, u.k i • c.Ri i) - u.j • c.R := by
  rw [Gₐ, Flux.geometric, Xa, smul_add, smul_smul, sq]

theorem recover_j (u : Data ι E) (hR : c.ℓ c.R = 1)
    (hRi : ∀ i, c.ℓ (c.Ri i) = 0) (hv : c.ℓ u.v = 0) :
    c.ℓ (Gₐ c u) = -u.j := by
  simp [Gₐ, Flux.geometric, Xa, map_sum, hR, hRi, hv]

/-- With frozen coefficients and M R = 0, the operator on J X − b R
contains no normal derivative of b. -/
def frozen (X : Dir ι → E) (b : Dir ι → ℝ) : E :=
  c.JL X - (c.D₀ b • c.R + ∑ i, b (y i) • c.C i c.R)

theorem JL_geometric (hR : c.M c.R = 0) (X : Dir ι → E) (b : Dir ι → ℝ) :
    c.JL (fun ν => Flux.geometric c.R (X ν) c.J (b ν)) = c.J • frozen c X b := by
  let H := fun ν => Flux.geometric c.R (X ν) c.J (b ν)
  have hd : c.D₀ H = c.J • c.D₀ X - c.D₀ b • c.R := by
    unfold H Flux.geometric
    rw [c.D₀_sub (fun ν => c.J • X ν) (fun ν => b ν • c.R), c.D₀_mul, c.D₀_smul]
  change c.JL H = _
  rw [frozen, Coeff.JL, Coeff.JL, ← c.D₀_C H, ← c.D₀_C X, hd]
  simp only [H, Flux.geometric, map_sub, map_smul, hR, smul_zero, sub_zero,
    Finset.sum_sub_distrib, ← Finset.smul_sum, smul_add, smul_sub]
  abel

/-- Express the differential operator in the state row using the unshifted Dᵢ. -/
theorem JL_add_scaled (v z : Dir ι → E) :
    c.JL (fun ν => c.J • v ν + z ν) = c.J • c.JL v + c.JL z := by
  rw [c.JL_add (fun ν => c.J • v ν) z]
  simp only [Coeff.JL, Coeff.along, map_smul, ← Finset.smul_sum,
    smul_comm c.σ c.J, smul_add]

variable {c} {x : Dir ι → Data ι E} {e : Errors ι E}

/-- The v equation provides the transverse derivatives of the slope sum. -/
theorem state_row (h : Raw c x e) :
    c.JL (fun ν => (x ν).v) +
      (∑ i, c.C i (∑ j, (x (y i)).k j • c.Ri j)) +
      c.s (x a) • c.R - c.J • (∑ i, c.s (x (y i)) • c.Ri i) = e.v := by
  rw [← h.v, Coeff.JL, smul_add]
  abel

/-- Cancel the normal derivative of k against the transverse derivative
of j. The second cancellation uses the k row for each index separately. -/
theorem slope_sum (h : Raw c x e) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) :
    c.JL (fun ν => ∑ i, (x ν).k i • c.Ri i) =
      (∑ i, (x (y i)).j • c.C i c.R) +
      c.J • ((∑ i, e.k i • c.Ri i) - c.J • (∑ i, c.s (x (y i)) • c.Ri i) +
        ∑ i, c.C i (∑ j, (x (y i)).k j • c.Ri j)) := by
  rw [Coeff.JL, ← c.D₀_C (fun ν => ∑ i, (x ν).k i • c.Ri i),
    c.D₀_sum (fun i ν => (x ν).k i • c.Ri i)]
  have hk (i : ι) : c.D₀ (fun ν => (x ν).k i) = e.k i - c.J * c.s (x (y i)) :=
    eq_sub_of_add_eq (h.k i)
  simp only [c.D₀_smul, hk, map_sum, map_smul, hRi, h.ak, sub_smul,
    Finset.sum_sub_distrib, Finset.smul_sum, mul_smul]

/-- The spacing equation in (geoG), after removing the common factor J. -/
theorem frozen_a (h : Raw c x e) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) :
    frozen c (fun ν => Xa c (x ν)) (fun ν => (x ν).j) =
      c.J • e.v - e.j • c.R + c.J • (∑ i, e.k i • c.Ri i) := by
  unfold frozen Xa
  rw [JL_add_scaled c (fun ν => (x ν).v) (fun ν => ∑ i, (x ν).k i • c.Ri i),
    slope_sum h hRi, ← state_row h, ← h.j]
  simp only [smul_add, smul_sub, add_smul, mul_smul]
  abel

/-- In the Y row the mixed derivatives interchange the two transverse
indices before the k equation can cancel their contribution. -/
theorem transverse_row (h : Raw c x e) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) (i : ι) :
    c.JL (fun ν => c.Y (x ν) i) =
      c.M (e.compat i) + (∑ j, (x (y j)).k i • c.C j c.R) +
        c.J • (c.ehat e i - c.s (x (y i)) • c.R) := by
  have hy : (∑ j, c.C j (c.Y (x (y j)) i)) =
      ∑ j, c.C j (c.Y (x (y i)) j) :=
    Finset.sum_congr rfl fun j _ => by rw [h.mixY i j]
  have hk : c.M (∑ j, (x (y i)).k j • c.Ri j) =
      ∑ j, (x (y j)).k i • c.C j c.R := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hRi, h.mixK i j]
  rw [Coeff.JL, ← c.D₀_C (fun ν => c.Y (x ν) i), hy, h.red3,
    map_add, map_add, hk, map_smul, ← h.red2 i, Coeff.Z]
  simp only [smul_add, smul_sub]
  abel

/-- The slope equation in (geoG), with F written as R + J V. -/
theorem frozen_i (h : Raw c x e) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) (i : ι) :
    frozen c (fun ν => c.Y (x ν) i) (fun ν => (x ν).k i) =
      c.J • e.w i - e.k i • (c.R + c.J • c.V) + c.M (e.compat i) := by
  rw [frozen, transverse_row h hRi, Coeff.ehat, smul_sub, smul_sub,
    smul_add (e.k i), smul_comm (e.k i) c.J]
  rw [← h.k i]
  simp only [add_smul, mul_smul, smul_add]
  abel

/-- The two equations use only the input rows and the polarization identities.
They hold without division by the spacing. -/
theorem geoG (h : Raw c x e) (hR : c.M c.R = 0) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) :
    c.JL (fun ν => Gₐ c (x ν)) =
      c.J • (c.J • e.v - e.j • c.R + c.J • (∑ i, e.k i • c.Ri i)) ∧
    ∀ i, c.JL (fun ν => Gᵢ c (x ν) i) =
      c.J • (c.J • e.w i - e.k i • (c.R + c.J • c.V) + c.M (e.compat i)) := by
  constructor
  · unfold Gₐ
    rw [JL_geometric c hR (fun ν => Xa c (x ν)) (fun ν => (x ν).j), frozen_a h hRi]
  · intro i
    unfold Gᵢ
    rw [JL_geometric c hR (fun ν => c.Y (x ν) i) (fun ν => (x ν).k i), frozen_i h hRi]

/-! ## The normal flux

The next identity includes the zero-spacing value. The quotient on
the left uses Lean's zero value for division by zero. The expression
on the right supplies the differentiable extension.
-/

theorem normal_flux (u : Data ι E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hM : ∀ x y, B (c.M x) y = B x (c.M y)) (hR : c.M c.R = 0) :
    (B (Gₐ c u) (c.M (Gₐ c u)) + ∑ i, B (Gᵢ c u i) (c.M (Gᵢ c u i))) / c.J =
      c.J * (∑ i, B (c.Y u i) (c.M (c.Y u i))) + c.J * B (Xa c u) (c.M (Xa c u)) := by
  by_cases hJ : c.J = 0
  · simp [hJ]
  · exact Flux.geometric_flux B c.M.toLinearMap Finset.univ c.R u.v c.Ri (c.Y u)
      hM hR c.J u.j u.k hJ

/-- One summand, written for a continuous bilinear form so that
the coefficient can itself be differentiated below. -/
theorem normal_term (B : E →L[ℝ] E →L[ℝ] ℝ) (M : E →L[ℝ] E)
    (R X : E) (J b : ℝ) (hM : ∀ z w, B (M z) w = B z (M w)) (hR : M R = 0) :
    let H := Flux.geometric R X J b
    B H (M H) / J = J * B X (M X) := by
  have hz : B R (M X) = 0 := by rw [← hM, hR]; simp
  dsimp only
  by_cases hJ : J = 0
  · simp [hJ]
  · apply (div_eq_iff hJ).mpr
    simp [Flux.geometric, map_smul, hR, hz, smul_eq_mul]
    ring

/-- Differentiating the simplified flux never requires the derivative of an
inverse power of J. At J = 0 the term with J' can still contribute. -/
theorem normal_deriv {J b : ℝ → ℝ} {X R : ℝ → E}
    {B : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {M : ℝ → E →L[ℝ] E}
    {J' s : ℝ} {X' : E} {B' : E →L[ℝ] E →L[ℝ] ℝ} {M' : E →L[ℝ] E}
    (hM : ∀ r z w, B r (M r z) w = B r z (M r w)) (hR : ∀ r, M r (R r) = 0)
    (dJ : HasDerivAt J J' s) (dX : HasDerivAt X X' s)
    (dB : HasDerivAt B B' s) (dM : HasDerivAt M M' s) :
    let H := fun r => Flux.geometric (R r) (X r) (J r) (b r)
    HasDerivAt (fun r => B r (H r) (M r (H r)) / J r)
      (J' * B s (X s) (M s (X s)) +
        J s * ((B' (X s) + B s X') (M s (X s)) + B s (X s) (M' (X s) + M s X'))) s := by
  dsimp only
  have hs (r : ℝ) := normal_term (B r) (M r) (R r) (X r) (J r) (b r) (hM r) (hR r)
  dsimp only at hs
  simp only [hs]
  exact dJ.mul ((dB.clm_apply dX).clm_apply (dM.clm_apply dX))

/-! ## Derivatives along coordinate curves

A frozen derivative differentiates only data. The expressions below
give the complementary terms, with the data held fixed.
-/

structure Variation (ι E : Type*) where
  J : ℝ
  R : E
  Ri : ι → E
  V : E

def coeffXa (u : Data ι E) (δ : Variation ι E) : E :=
  δ.J • u.v + ∑ i, u.k i • δ.Ri i

def coeffGa (c : Coeff ι E) (u : Data ι E) (δ : Variation ι E) : E :=
  c.J • coeffXa u δ + δ.J • Xa c u - u.j • δ.R

def coeffGi (c : Coeff ι E) (u : Data ι E) (δ : Variation ι E) (i : ι) : E :=
  δ.J • c.Y u i - c.J • (u.k i • δ.V) - u.k i • δ.R

/-- The hypotheses specify values and derivatives of the inputs only. -/
structure Realizes (b : Curve ι E) (c : Coeff ι E) (u du : Data ι E)
    (δ : Variation ι E) : Prop where
  coeff : b.coeff 0 = c
  data : b.data 0 = u
  dJ : HasDerivAt (fun r => (b.coeff r).J) δ.J 0
  dR : HasDerivAt (fun r => (b.coeff r).R) δ.R 0
  dRi : ∀ i, HasDerivAt (fun r => (b.coeff r).Ri i) (δ.Ri i) 0
  dV : HasDerivAt (fun r => (b.coeff r).V) δ.V 0
  dj : HasDerivAt (fun r => (b.data r).j) du.j 0
  dk : ∀ i, HasDerivAt (fun r => (b.data r).k i) (du.k i) 0
  dv : HasDerivAt (fun r => (b.data r).v) du.v 0
  dw : ∀ i, HasDerivAt (fun r => (b.data r).w i) (du.w i) 0

variable {u du : Data ι E} {δ : Variation ι E} {b : Curve ι E}

theorem Realizes.derivXa (h : Realizes b c u du δ) :
    HasDerivAt (fun r => Xa (b.coeff r) (b.data r)) (Xa c du + coeffXa u δ) 0 := by
  have hs := HasDerivAt.sum (u := Finset.univ)
    (A := fun i r => (b.data r).k i • (b.coeff r).Ri i)
    (A' := fun i => (b.data 0).k i • δ.Ri i + du.k i • (b.coeff 0).Ri i)
    fun i _ => (h.dk i).smul (h.dRi i)
  have hd := (h.dJ.smul h.dv).add hs
  rw [h.coeff, h.data] at hd
  convert hd using 1
  simp only [Xa, coeffXa, Finset.sum_add_distrib]
  abel

theorem Realizes.derivGa (h : Realizes b c u du δ) :
    HasDerivAt (fun r => Gₐ (b.coeff r) (b.data r)) (Gₐ c du + coeffGa c u δ) 0 := by
  have hd := (h.dJ.smul h.derivXa).sub (h.dj.smul h.dR)
  rw [h.coeff, h.data] at hd
  convert hd using 1
  simp only [Gₐ, Flux.geometric, coeffGa, smul_add]
  abel

omit [Fintype ι] in
theorem Realizes.derivGi (h : Realizes b c u du δ) (i : ι) :
    HasDerivAt (fun r => Gᵢ (b.coeff r) (b.data r) i) (Gᵢ c du i + coeffGi c u δ i) 0 := by
  have hy := (h.dw i).sub ((h.dk i).smul h.dV)
  have hd := (h.dJ.smul hy).sub ((h.dk i).smul h.dR)
  rw [h.coeff, h.data] at hd
  convert hd using 1
  simp only [Gᵢ, Flux.geometric, coeffGi, Coeff.Y, smul_add, smul_sub]
  abel

/-- The actual geometric equations with every differentiated coefficient
accounted for by the two terms on which JL acts on the right. -/
theorem actual (h : Raw c x e) (hR : c.M c.R = 0) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (u : Data ι E) (δ : Dir ι → Variation ι E) (b : Dir ι → Curve ι E)
    (hb : ∀ ν, Realizes (b ν) c u (x ν) (δ ν)) :
    c.JL (fun ν => deriv (fun r => Gₐ ((b ν).coeff r) ((b ν).data r)) 0) =
      c.J • (c.J • e.v - e.j • c.R + c.J • (∑ i, e.k i • c.Ri i)) +
        c.JL (fun ν => coeffGa c u (δ ν)) ∧
    ∀ i, c.JL (fun ν => deriv (fun r => Gᵢ ((b ν).coeff r) ((b ν).data r) i) 0) =
      c.J • (c.J • e.w i - e.k i • (c.R + c.J • c.V) + c.M (e.compat i)) +
        c.JL (fun ν => coeffGi c u (δ ν) i) := by
  obtain ⟨ha, hi⟩ := geoG h hR hRi
  constructor
  · simp only [fun ν => (hb ν).derivGa.deriv]
    rw [c.JL_add (fun ν => Gₐ c (x ν)) (fun ν => coeffGa c u (δ ν)), ha]
  · intro i
    simp only [fun ν => ((hb ν).derivGi i).deriv]
    rw [c.JL_add (fun ν => Gᵢ c (x ν) i) (fun ν => coeffGi c u (δ ν) i), hi]

end
end Cusp.Geometric

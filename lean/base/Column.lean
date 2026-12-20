import Cusp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The state and transverse equations in Section 5

Fix one commutation index and one graph point. The transverse set is any finite
type. The four entries of `Data` are the commuted variables. An array indexed
by `Dir` records their first partial derivatives. `Raw` states the input
equations from Section 4. The first part of this file uses pointwise algebra
only. In the last part we verify the product rules along coordinate curves.
-/

namespace Cusp.Column

noncomputable section

inductive Dir (ι : Type*) where
  | t
  | a
  | y (i : ι)

open Dir

structure Data (ι E : Type*) where
  j : ℝ
  k : ι → ℝ
  v : E
  w : ι → E

structure Errors (ι E : Type*) extends Data ι E where
  compat : ι → E

structure Coeff (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  J : ℝ
  σ : ℝ
  d : ι → ℝ
  M : E →L[ℝ] E
  D : ι → E →L[ℝ] E
  R : E
  Ri : ι → E
  V : E
  ℓ : E →L[ℝ] ℝ

/-- The three coefficients of the two columns, differentiated in one direction. -/
structure Change (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  M : E →L[ℝ] E
  C : ι → E →L[ℝ] E
  V : E

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Coeff

variable (c : Coeff ι E)

/-- The shift from the physical transverse matrices to the moving frame. -/
def C (i : ι) : E →L[ℝ] E := c.D i + c.d i • ContinuousLinearMap.id ℝ E

theorem C_apply (i : ι) (u : E) : c.C i u = c.D i u + c.d i • u := rfl

def P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - c.ℓ.smulRight c.R

/-- Under the graph normalization, P takes values in the state hyperplane. -/
theorem P_range (hR : c.ℓ c.R = 1) (u : E) : c.ℓ (c.P u) = 0 := by
  change c.ℓ (u - c.ℓ u • c.R) = 0
  rw [map_sub, map_smul, hR, smul_eq_mul, mul_one, sub_self]

theorem P_fixed (u : E) (hu : c.ℓ u = 0) : c.P u = u := by
  change u - c.ℓ u • c.R = u
  rw [hu, zero_smul, sub_zero]

def Y (x : Data ι E) (i : ι) := x.w i - x.k i • c.V

def ehat (e : Errors ι E) (i : ι) := e.w i - e.k i • c.V

variable [Fintype ι]

def Z (x : Data ι E) := c.M x.v + ∑ i, c.C i (c.Y x i)

/-- The scalar in the raw rows, before identifying it with a projection of Z. -/
def s (x : Data ι E) :=
  (∑ i, c.ℓ (c.C i c.V) * x.k i) - c.ℓ (c.M x.v + ∑ i, c.D i (x.w i))

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

def along (f : Dir ι → A) := f t + c.σ • f a

def D₀ (f : Dir ι → A) := c.along f - ∑ i, c.d i • f (y i)

/-- J times the full first-order operator, meaningful also at J = 0. -/
def JL (f : Dir ι → E) :=
  c.M (f a) + c.J • (c.along f + ∑ i, c.D i (f (y i)))

theorem D₀_C (f : Dir ι → E) :
    c.D₀ f + ∑ i, c.C i (f (y i)) = c.along f + ∑ i, c.D i (f (y i)) := by
  simp only [D₀, C_apply, Finset.sum_add_distrib]
  abel

theorem D₀_sub (f g : Dir ι → A) :
    c.D₀ (fun ν => f ν - g ν) = c.D₀ f - c.D₀ g := by
  simp only [D₀, along, smul_sub, Finset.sum_sub_distrib]
  abel

theorem D₀_add (f g : Dir ι → A) :
    c.D₀ (fun ν => f ν + g ν) = c.D₀ f + c.D₀ g := by
  simp only [D₀, along, smul_add, Finset.sum_add_distrib]
  abel

theorem D₀_smul (f : Dir ι → ℝ) (u : E) :
    c.D₀ (fun ν => f ν • u) = c.D₀ f • u := by
  simp only [D₀, along, add_smul, sub_smul, Finset.sum_smul, smul_smul, smul_eq_mul]

theorem D₀_sum (f : ι → Dir ι → A) :
    c.D₀ (fun ν => ∑ i, f i ν) = ∑ i, c.D₀ (f i) := by
  simp only [D₀, along, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => c.d i • f j (y i))]

theorem D₀_map (L : E →L[ℝ] E) (f : Dir ι → E) :
    c.D₀ (fun ν => L (f ν)) = L (c.D₀ f) := by
  simp only [D₀, along, map_sub, map_add, map_sum, map_smul]

theorem D₀_Y (x : Dir ι → Data ι E) (i : ι) :
    c.D₀ (fun ν => c.Y (x ν) i) =
      c.D₀ (fun ν => (x ν).w i) - c.D₀ (fun ν => (x ν).k i) • c.V := by
  unfold Y
  rw [c.D₀_sub (fun ν => (x ν).w i) (fun ν => (x ν).k i • c.V), c.D₀_smul]

theorem D₀_Z (x : Dir ι → Data ι E) :
    c.D₀ (fun ν => c.Z (x ν)) = c.M (c.D₀ (fun ν => (x ν).v)) +
      ∑ i, c.C i (c.D₀ (fun ν => c.Y (x ν) i)) := by
  unfold Z
  rw [c.D₀_add (fun ν => c.M (x ν).v) (fun ν => ∑ i, c.C i (c.Y (x ν) i)),
    c.D₀_map c.M (fun ν => (x ν).v),
    c.D₀_sum (fun i ν => c.C i (c.Y (x ν) i))]
  exact congrArg (c.M (c.D₀ (fun ν => (x ν).v)) + ·)
    (Finset.sum_congr rfl fun i _ => c.D₀_map (c.C i) (fun ν => c.Y (x ν) i))

theorem s_eq (x : Data ι E) (hV : c.ℓ c.V = 0) (hw : ∀ i, c.ℓ (x.w i) = 0) :
    c.s x = -c.ℓ (c.Z x) := by
  simp only [s, Z, Y, map_sub, map_sum, map_add, map_smul, C_apply,
    hV, hw, smul_zero, mul_zero, add_zero, smul_eq_mul, Finset.sum_sub_distrib]
  have he : (∑ i, c.ℓ (c.D i c.V) * x.k i) = ∑ i, x.k i * c.ℓ (c.D i c.V) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  ring

end Coeff

/-- All rows are written before any projection or change to Y,Z. Here
`x ν` means ∂ν of the commuted variables. The last three constraints
are the mixed derivative identities. -/
structure Raw [Fintype ι] (c : Coeff ι E) (x : Dir ι → Data ι E)
    (e : Errors ι E) : Prop where
  j : c.D₀ (fun ν => (x ν).j) + c.J * c.s (x a) = e.j
  k : ∀ i, c.D₀ (fun ν => (x ν).k i) + c.J * c.s (x (y i)) = e.k i
  v : c.J • c.along (fun ν => (x ν).v) + c.M (x a).v +
      c.J • (∑ i, c.D i (x (y i)).v) +
      (∑ i, c.C i (∑ j, (x (y i)).k j • c.Ri j)) +
      c.s (x a) • c.R - c.J • (∑ i, c.s (x (y i)) • c.Ri i) = e.v
  w : ∀ i, c.along (fun ν => (x ν).w i) + (∑ j, c.D j ((x (y j)).w i)) +
      c.M (x (y i)).v + c.s (x (y i)) • (c.R + c.J • c.V) -
      (∑ j, (x (y j)).k i • c.C j c.V) = e.w i
  compat : ∀ i, (x a).w i - c.J • (x (y i)).v -
      (∑ j, (x (y i)).k j • c.Ri j) - (x (y i)).j • c.V = e.compat i
  ak : ∀ i, (x a).k i = (x (y i)).j
  mixK : ∀ i j, (x (y i)).k j = (x (y j)).k i
  mixW : ∀ i j, (x (y i)).w j = (x (y j)).w i

variable [Fintype ι] {c : Coeff ι E} {x : Dir ι → Data ι E} {e : Errors ι E}

namespace Raw

variable (h : Raw c x e)

include h

theorem mixY (i j : ι) : c.Y (x (y j)) i = c.Y (x (y i)) j := by
  rw [Coeff.Y, Coeff.Y, h.mixK j i, h.mixW j i]

theorem red3 (i : ι) :
    c.Y (x a) i = c.J • (x (y i)).v + (∑ j, (x (y i)).k j • c.Ri j) + e.compat i := by
  rw [Coeff.Y, h.ak, ← h.compat i]
  abel

theorem red1 :
    c.J • c.D₀ (fun ν => (x ν).v) + c.Z (x a) + c.s (x a) • c.R -
      c.J • (∑ i, c.s (x (y i)) • c.Ri i) = e.v + ∑ i, c.C i (e.compat i) := by
  have hd := congrArg (fun u : E => c.J • u) (c.D₀_C (fun ν => (x ν).v))
  simp only [smul_add] at hd
  have hz : c.Z (x a) = c.M (x a).v + (c.J • (∑ i, c.C i (x (y i)).v) +
      (∑ i, c.C i (∑ j, (x (y i)).k j • c.Ri j)) + ∑ i, c.C i (e.compat i)) := by
    simp only [Coeff.Z, h.red3, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
  rw [hz, ← h.v]
  rw [show c.J • c.D₀ (fun ν => (x ν).v) =
    c.J • c.along (fun ν => (x ν).v) + c.J • (∑ i, c.D i (x (y i)).v) -
      c.J • (∑ i, c.C i (x (y i)).v) from eq_sub_of_add_eq hd]
  abel

theorem red2 (i : ι) :
    c.D₀ (fun ν => c.Y (x ν) i) + c.Z (x (y i)) + c.s (x (y i)) • c.R = c.ehat e i := by
  have hz : c.Z (x (y i)) = c.M (x (y i)).v +
      ((∑ j, c.C j ((x (y j)).w i)) - ∑ j, (x (y j)).k i • c.C j c.V) := by
    unfold Coeff.Z
    rw [← Finset.sum_sub_distrib]
    refine congrArg (c.M (x (y i)).v + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [h.mixY j i, Coeff.Y, map_sub, map_smul]
  rw [hz, c.D₀_Y, Coeff.ehat, ← h.w i, ← h.k i, ← c.D₀_C (fun ν => (x ν).w i)]
  rw [add_smul, smul_add, smul_smul, mul_comm (c.s (x (y i)))]
  abel

/-- All scalar derivatives cancel while coefficients are frozen. -/
theorem frozenZ (hR : c.M c.R = 0) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) :
    c.JL (fun ν => c.Z (x ν)) =
      c.M (e.v + ∑ i, c.C i (e.compat i)) + c.J • (∑ i, c.C i (c.ehat e i)) := by
  have hf := Cusp.Flux.frozen_state c.M.toLinearMap Finset.univ
    (fun i => (c.C i).toLinearMap) c.R c.Ri hR hRi c.J (c.s (x a))
    (fun i => c.s (x (y i))) _ _ (fun i => c.D₀ (fun ν => c.Y (x ν) i) +
      c.Z (x (y i))) (c.ehat e) h.red1 h.red2
  refine Eq.trans ?_ hf
  rw [Coeff.JL, ← c.D₀_C (fun ν => c.Z (x ν)), c.D₀_Z]
  simp only [ContinuousLinearMap.coe_coe, map_add, map_smul, Finset.sum_add_distrib, smul_add]
  abel

end Raw

namespace Coeff

variable (c : Coeff ι E)

/-- The derivatives before collecting terms where a coefficient is hit. -/
def dY (u du : Data ι E) (δ : Change ι E) (i : ι) :=
  du.w i - (u.k i • δ.V + du.k i • c.V)

def dZ (u du : Data ι E) (δ : Change ι E) :=
  δ.M u.v + c.M du.v + ∑ i, (δ.C i (c.Y u i) + c.C i (c.dY u du δ i))

def T (u : Data ι E) (δ : Change ι E) :=
  δ.M u.v + ∑ i, (δ.C i (c.Y u i) - u.k i • c.C i δ.V)

def Q (e : Errors ι E) (u : Data ι E) (δ : Dir ι → Change ι E) :=
  e.v + (∑ i, c.C i (e.compat i)) + c.T u (δ a)

def Q₀ (e : Errors ι E) (u : Data ι E) (δ : Dir ι → Change ι E) :=
  (∑ i, c.C i (c.ehat e i)) + c.T u (δ t) + c.σ • c.T u (δ a) +
    ∑ i, c.D i (c.T u (δ (y i)))

omit [Fintype ι] in
theorem dY_restore (u du : Data ι E) (δ : Change ι E) (i : ι) :
    c.dY u du δ i = c.Y du i - u.k i • δ.V := by
  unfold dY Y
  abel

theorem dZ_restore (u du : Data ι E) (δ : Change ι E) :
    c.dZ u du δ = c.Z du + c.T u δ := by
  simp only [dZ, dY_restore, Z, T, map_sub, map_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

theorem JL_add (f g : Dir ι → E) :
    c.JL (fun ν => f ν + g ν) = c.JL f + c.JL g := by
  simp only [JL, along, map_add, smul_add, Finset.sum_add_distrib]
  abel

theorem D₀_mul (r : ℝ) (f : Dir ι → E) :
    c.D₀ (fun ν => r • f ν) = r • c.D₀ f := by
  simp only [D₀, along, smul_sub, smul_add, Finset.smul_sum, smul_comm c.σ r]
  rw [show (∑ i, c.d i • r • f (y i)) = ∑ i, r • c.d i • f (y i) from
    Finset.sum_congr rfl fun i _ => smul_comm (c.d i) r (f (y i))]

end Coeff

namespace Raw

variable (h : Raw c x e)

include h

/-- For actual derivatives the mixed transverse difference is exactly
the contribution from differentiating the coefficient V. -/
theorem mixed_actual (u : Data ι E) (δ : Dir ι → Change ι E) (i j : ι) :
    c.dY u (x (y j)) (δ (y j)) i - c.dY u (x (y i)) (δ (y i)) j =
      -(u.k i • (δ (y j)).V) + u.k j • (δ (y i)).V := by
  rw [Coeff.dY_restore, Coeff.dY_restore, h.mixY i j]
  abel

/-- The full state equation (Z). Every contribution without J is an image
of M. The coefficient derivatives in Q and Q₀ are explicit. -/
theorem state (hR : c.M c.R = 0) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (u : Data ι E) (δ : Dir ι → Change ι E) :
    c.JL (fun ν => c.dZ u (x ν) (δ ν)) = c.M (c.Q e u δ) + c.J • c.Q₀ e u δ := by
  simp only [Coeff.dZ_restore]
  rw [c.JL_add (fun ν => c.Z (x ν)) (fun ν => c.T u (δ ν)), h.frozenZ hR hRi]
  unfold Coeff.JL Coeff.along Coeff.Q Coeff.Q₀
  simp only [map_add, smul_add, map_sum]
  abel

/-- The full transverse equation (transport), with the oblique projection
onto the state hyperplane along the selected eigenvector. -/
theorem transport (hV : c.ℓ c.V = 0) (i : ι) (hw : ∀ j, c.ℓ ((x (y i)).w j) = 0)
    (u : Data ι E) (δ : Dir ι → Change ι E) :
    c.D₀ (fun ν => c.dY u (x ν) (δ ν) i) =
      -c.P (c.dZ u (x (y i)) (δ (y i))) + c.ehat e i + c.P (c.T u (δ (y i))) -
        u.k i • c.D₀ (fun ν => (δ ν).V) := by
  simp only [Coeff.dY_restore, Coeff.dZ_restore]
  rw [c.D₀_sub (fun ν => c.Y (x ν) i) (fun ν => u.k i • (δ ν).V),
    c.D₀_mul (u.k i) (fun ν => (δ ν).V), ← h.red2 i, c.s_eq _ hV hw, map_add, neg_smul]
  rw [show c.P (c.Z (x (y i))) = c.Z (x (y i)) - c.ℓ (c.Z (x (y i))) • c.R from rfl]
  abel

end Raw

/-! ## Verification by differentiation

Along a coordinate line the point is parametrized by r = 0. Only the
derivatives of coefficients actually present in the columns are required.
The conclusions below are about Lean's `deriv` of the variable columns.
-/

structure Curve (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  coeff : ℝ → Coeff ι E
  data : ℝ → Data ι E

namespace Curve

variable {u du : Data ι E} {δ : Change ι E} {b : Curve ι E}

/-- Realization of the pointwise data by actual coefficient and state
functions. No differential equation is included in these hypotheses. -/
structure Realizes (b : Curve ι E) (c : Coeff ι E) (u du : Data ι E)
    (δ : Change ι E) : Prop where
  coeff : b.coeff 0 = c
  data : b.data 0 = u
  dM : HasDerivAt (fun r => (b.coeff r).M) δ.M 0
  dC : ∀ i, HasDerivAt (fun r => (b.coeff r).C i) (δ.C i) 0
  dV : HasDerivAt (fun r => (b.coeff r).V) δ.V 0
  dv : HasDerivAt (fun r => (b.data r).v) du.v 0
  dw : ∀ i, HasDerivAt (fun r => (b.data r).w i) (du.w i) 0
  dk : ∀ i, HasDerivAt (fun r => (b.data r).k i) (du.k i) 0

def Y (b : Curve ι E) (i : ι) (r : ℝ) := (b.coeff r).Y (b.data r) i

def Z (b : Curve ι E) (r : ℝ) := (b.coeff r).Z (b.data r)

omit [Fintype ι] in
theorem Realizes.derivY (h : b.Realizes c u du δ) (i : ι) :
    HasDerivAt (b.Y i) (c.dY u du δ i) 0 := by
  have hd := (h.dw i).sub ((h.dk i).smul h.dV)
  rw [h.data, h.coeff] at hd
  exact hd

theorem Realizes.derivZ (h : b.Realizes c u du δ) :
    HasDerivAt b.Z (c.dZ u du δ) 0 := by
  have hm := h.dM.clm_apply h.dv
  rw [h.data, h.coeff] at hm
  have hi : ∀ i, HasDerivAt (fun r => (b.coeff r).C i (b.Y i r))
      (δ.C i (c.Y u i) + c.C i (c.dY u du δ i)) 0 := by
    intro i
    have hd := (h.dC i).clm_apply (h.derivY i)
    rw [show b.Y i 0 = c.Y u i by unfold Y; rw [h.coeff, h.data], h.coeff] at hd
    exact hd
  exact hm.add (HasDerivAt.sum (u := Finset.univ)
    (A := fun i r => (b.coeff r).C i (b.Y i r))
    (A' := fun i => δ.C i (c.Y u i) + c.C i (c.dY u du δ i)) fun i _ => hi i)

end Curve

/-- Both equations, now using actual coordinate derivatives. There is no
division by J and the transverse index type has arbitrary finite size. -/
theorem equations (h : Raw c x e)
    (hR : c.M c.R = 0) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (hV : c.ℓ c.V = 0) (hw : ∀ i j, c.ℓ ((x (y i)).w j) = 0)
    (u : Data ι E) (δ : Dir ι → Change ι E) (b : Dir ι → Curve ι E)
    (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν)) :
    c.JL (fun ν => deriv (b ν).Z 0) = c.M (c.Q e u δ) + c.J • c.Q₀ e u δ ∧
    ∀ i, c.D₀ (fun ν => deriv ((b ν).Y i) 0) =
      -c.P (deriv (b (y i)).Z 0) + c.ehat e i + c.P (c.T u (δ (y i))) -
        u.k i • c.D₀ (fun ν => deriv (fun r => ((b ν).coeff r).V) 0) := by
  simp only [fun ν => (hb ν).derivZ.deriv, fun ν i => ((hb ν).derivY i).deriv,
    fun ν => (hb ν).dV.deriv]
  exact ⟨h.state hR hRi u δ, fun i => h.transport hV i (hw i) u δ⟩

end
end Cusp.Column

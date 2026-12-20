import Coercive
import Multiplier
import Balances

/-!
# From the normal multiplier to the low order balance

The coefficient family fixes cM. The two coefficient derivatives below
use that family's A, AM and AM², with M acting on the first argument.
A column records the Z vector and the length of its transverse columns.
After extracting compression and the negative square we retain a signed
remainder, so flux divergences can still be integrated before estimation.
-/

namespace Cusp.LowTest

open Coercive LocalEnergy MeasureTheory Spatial Orders
noncomputable section

variable {K V : Type*} [TopologicalSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : Family K V}

/-- The orthogonal complement is invariant, and projecting the image
of the normal operator leaves it unchanged. -/
theorem perp_image (f : Family K V) (k : K) (z : V) :
    f.perp k (f.M k z) = f.M k z := by
  rw [Family.perp, ← f.adjoint, f.null]
  simp

theorem split_sq (f : Family K V) (k : K) (z : V) :
    f.sq k z = f.sq k (f.perp k z) + f.sq k (z - f.perp k z) := by
  let u := f.perp k z
  have he : z - u = (f.A k (f.R k) z / f.sq k (f.R k)) • f.R k := by
    unfold u Family.perp
    rw [sub_sub_cancel]
  have h : f.A k (z - u) u = 0 := by
    rw [he, map_smul, ContinuousLinearMap.smul_apply, f.perpendicular k z, smul_zero]
  have hv := (f.symm k u (z-u)).trans h
  have hadd : f.sq k (u + (z-u)) = f.sq k u + f.sq k (z-u) := by
    simp only [Family.sq, map_add, ContinuousLinearMap.add_apply, h, hv, zero_add, add_zero]
  rwa [add_sub_cancel] at hadd

def B (f : Family K V) (k : K) : Form V := (f.A k).comp (f.M k)
def Q (f : Family K V) (k : K) : Form V := (B f k).comp (f.M k)

/-- Only the t and a slices through the point are differentiated. -/
structure Jet (f : Family K V) where
  t : ℝ
  a : ℝ
  κ : ℝ → ℝ → K
  J : ℝ → ℝ → ℝ
  σ : ℝ → ℝ → ℝ
  ω : ℝ → ℝ
  Jt : ℝ
  Ja : ℝ
  σa : ℝ
  ω' : ℝ
  At : Form V
  Aa : Form V
  Bt : Form V
  Ba : Form V
  Qa : Form V
  dJt : HasDerivAt (fun s => J s a) Jt t
  dJa : HasDerivAt (J t) Ja a
  dσa : HasDerivAt (σ t) σa a
  dω : HasDerivAt ω ω' a
  dAt : HasDerivAt (fun s => f.A (κ s a)) At t
  dAa : HasDerivAt (fun b => f.A (κ t b)) Aa a
  dBt : HasDerivAt (fun s => B f (κ s a)) Bt t
  dBa : HasDerivAt (fun b => B f (κ t b)) Ba a
  dQa : HasDerivAt (fun b => Q f (κ t b)) Qa a

namespace Jet

variable (j : Jet f)

def k := j.κ j.t j.a

def drift := j.Jt + j.σ j.t j.a * j.Ja

def test (ν s b : ℝ) := f.A (j.κ s b) - (ν * j.ω b) • B f (j.κ s b)

def production (ν : ℝ) : Form V :=
  deriv (fun s => j.J s j.a • j.test ν s j.a) j.t +
  deriv (fun b => (j.J j.t b * j.σ j.t b) • j.test ν j.t b +
    (B f (j.κ j.t b) - (ν * j.ω b) • Q f (j.κ j.t b))) j.a

def error (ν : ℝ) : Form V :=
  Multiplier.remainder (j.J j.t j.a) j.Jt j.Ja (j.σ j.t j.a) j.σa
    (ν * j.ω j.a) (ν * j.ω') (f.A j.k) (B f j.k) j.At j.Aa j.Bt j.Ba j.Qa

/-- The square comes from differentiating the actual normal flux. -/
theorem expansion (ν : ℝ) (z : V) :
    j.production ν z z = j.drift * f.sq j.k z + j.Ba z z -
      ν * j.ω' * f.sq j.k (f.M j.k z) + j.error ν z z := by
  have hm : j.production ν = j.drift • f.A j.k + j.Ba - (ν * j.ω') • Q f j.k +
      j.error ν :=
    Multiplier.matrix (A := fun s b => f.A (j.κ s b)) (B := fun s b => B f (j.κ s b))
      (Q := fun s b => Q f (j.κ s b)) ν j.dJt j.dJa j.dσa j.dω j.dAt j.dAa j.dBt j.dBa j.dQa
  have hq : Q f j.k z z = f.sq j.k (f.M j.k z) := f.adjoint j.k (f.M j.k z) z
  simp only [hm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hq, Family.sq]

end Jet

/-- Data common to the columns at one spatial point. θ is the central
indicator. λ is the common compressive part L[R] of the two drifts, and
dy is the full transverse drift. -/
structure Point (f : Family K V) where
  j : Jet f
  χ : ℝ
  θ : ℝ
  lam : ℝ
  dy : ℝ
  mask : 0 ≤ θ
  cutoff : θ ≤ χ ^ 2
  normal : θ ≤ χ ^ 2 * j.ω'

namespace Point

/-- The actual central indicator satisfies both cutoff conditions.
The integrals outside the central set can have arbitrary width. -/
def of_strip (j : Jet f) (χ lam dy : ℝ) (center : Prop) [Decidable center]
    (hχ : center → χ = 1) (hω : center → j.ω' = 1) (hs : 0 ≤ j.ω') : Point f where
  j := j
  χ := χ
  θ := if center then 1 else 0
  lam := lam
  dy := dy
  mask := by split <;> norm_num
  cutoff := by
    split
    next h => simp [hχ h]
    next => exact sq_nonneg _
  normal := by
    split
    next h => simp [hχ h, hω h]
    next => exact mul_nonneg (sq_nonneg _) hs

variable (p : Point f)

def x2 (z : V) := p.θ * f.sq p.j.k (f.perp p.j.k z)

def y2 (z : V) (y : ℝ) :=
  p.θ * (f.sq p.j.k (z - f.perp p.j.k z) + y^2)

def raw (ν : ℝ) (z : V) (y : ℝ) :=
  p.χ^2 * (p.j.production ν z z + p.dy * y^2)

/-- The remaining coefficient terms contain the drift errors, the
derivative of AM and the exact remainder from the product rule. -/
def residual (ν : ℝ) (z : V) (y : ℝ) :=
  p.χ^2 * ((p.j.drift - p.lam) * f.sq p.j.k z + (p.dy - p.lam) * y^2 +
    p.j.Ba z z + p.j.error ν z z)

theorem x2_nonneg (z : V) : 0 ≤ p.x2 z := mul_nonneg p.mask (f.sq_nonneg _ _)

theorem y2_nonneg (z : V) (y : ℝ) : 0 ≤ p.y2 z y :=
  mul_nonneg p.mask (add_nonneg (f.sq_nonneg _ _) (sq_nonneg _))

theorem lengths (z : V) (y : ℝ) :
    p.x2 z + p.y2 z y = p.θ * (f.sq p.j.k z + y^2) := by
  unfold x2 y2
  rw [← mul_add, ← add_assoc, ← split_sq]

theorem column [CompactSpace K] [FiniteDimensional ℝ V] {ν c₀ : ℝ}
    (hν : 0 ≤ ν) (hc : 0 ≤ c₀) (hl : p.lam ≤ -c₀) (z : V) (y : ℝ) :
    p.raw ν z y ≤ -c₀ * (p.x2 z + p.y2 z y) - ν * f.cM * p.x2 z + p.residual ν z y := by
  have hd : p.χ^2 * p.lam ≤ p.θ * (-c₀) :=
    (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans
      (mul_le_mul_of_nonpos_right p.cutoff (neg_nonpos.mpr hc))
  have hd' := mul_le_mul_of_nonneg_right hd
    (add_nonneg (f.sq_nonneg p.j.k z) (sq_nonneg y))
  have hm : f.cM * p.x2 z ≤ p.χ^2 * p.j.ω' * f.sq p.j.k (f.M p.j.k z) := by
    rw [x2, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (f.projected_bound p.j.k z) p.mask).trans
      (mul_le_mul_of_nonneg_right p.normal (f.sq_nonneg _ _))
  rw [raw, Jet.expansion, p.lengths, residual]
  linarith only [hd', mul_le_mul_of_nonneg_left hm hν]

end Point

/-- The same coefficient data are used for every derivative index.
The signed term other includes the divergence and the source pairings. -/
structure Columns (f : Family K V) (ι : Type*) where
  p : Point f
  Z : ι → V
  Y : ι → ℝ
  other : ι → ℝ

namespace Columns

variable {ι : Type*} (v : Columns f ι) (T : Finset ι) (β : ι → ℝ) (r : ℝ)

def x := Real.sqrt (weighted T β r (fun i => v.p.x2 (v.Z i)))

def y := Real.sqrt (weighted T β r (fun i => v.p.y2 (v.Z i) (v.Y i)))

def errors (ν : ℝ) :=
  weighted T β r (fun i => v.p.residual ν (v.Z i) (v.Y i) + v.other i)

theorem xsq (hr : 0 ≤ r) :
    (v.x T β r)^2 = weighted T β r (fun i => v.p.x2 (v.Z i)) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.rpow_nonneg hr _) (v.p.x2_nonneg _))

theorem ysq (hr : 0 ≤ r) :
    (v.y T β r)^2 = weighted T β r (fun i => v.p.y2 (v.Z i) (v.Y i)) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.rpow_nonneg hr _) (v.p.y2_nonneg _ _))

variable [CompactSpace K] [FiniteDimensional ℝ V]

/-- The two negative terms are obtained before applying any estimates
to the signed errors. In particular cM does not depend on T or β. -/
theorem estimate {c₀ ν : ℝ} {rate : ι → ℝ} (hr : 0 ≤ r)
    (hν : 0 ≤ ν) (hc : 0 ≤ c₀) (hl : v.p.lam ≤ -c₀)
    (eq : ∀ i ∈ T, rate i = v.p.raw ν (v.Z i) (v.Y i) + v.other i) :
    weighted T β r rate ≤ -c₀ * ((v.x T β r)^2 + (v.y T β r)^2) -
      ν * f.cM * (v.x T β r)^2 + v.errors T β r ν := by
  rw [v.xsq T β r hr, v.ysq T β r hr]
  unfold errors weighted
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [eq i hi]
  have h := v.p.column hν hc hl (v.Z i) (v.Y i)
  refine (mul_le_mul_of_nonneg_left (add_le_add h (le_refl (v.other i)))
    (Real.rpow_nonneg hr (2 * β i))).trans_eq ?_
  ring

end Columns

variable {Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace K] [FiniteDimensional ℝ V]
  {a b t r c₀ A G ν δ D E W : ℝ} {m : Measure Ω} {T : Finset ι}
  {β : ι → ℝ} {g : ι → Density Ω a b}

/-- Build the input to Balances.lower. The rate identity uses the actual
coefficient derivatives. The pointwise error budget contains neither
compression nor a negative square. The source still needs only its
integrated square bound, and rest can include signed divergences. -/
def toLower (v : Ω → Columns f ι) (u rest : Ω → ℝ)
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hc : 0 ≤ c₀) (hl : ∀ z, (v z).p.lam ≤ -c₀)
    (eq : ∀ z, ∀ i ∈ T, (g i).rate t z =
      (v z).p.raw ν ((v z).Z i) ((v z).Y i) + (v z).other i)
    (budget : ∀ z, (v z).errors T β r ν ≤
      D*ν*δ*(((v z).x T β r)^2 + ((v z).y T β r)^2) +
      A*(((v z).x T β r)^2 + (v z).x T β r * (v z).y T β r) +
      (v z).x T β r * u z + rest z)
    (ix : Integrable (fun z => ((v z).x T β r)^2) m)
    (iy : Integrable (fun z => ((v z).y T β r)^2) m)
    (iu : Integrable (fun z => u z ^ 2) m) (ir : Integrable rest m)
    (source : (∫ z, u z ^ 2 ∂m) ≤ G*((∫ z, ((v z).x T β r)^2 ∂m) +
      (∫ z, ((v z).y T β r)^2 ∂m) + E))
    (total : (∫ z, rest z ∂m) ≤ W) :
    Balances.Lower m T β g t r c₀ f.cM A G ν δ D E W where
  x := fun z => (v z).x T β r
  y := fun z => (v z).y T β r
  u := u
  rest := rest
  ix := ix
  iy := iy
  iu := iu
  ir := ir
  source := source
  total := total
  local_bound := by
    intro z
    have h := (v z).estimate T β r (rate := fun i => (g i).rate t z)
      hr hν hc (hl z) (eq z)
    exact h.trans ((add_le_add le_rfl (budget z)).trans_eq (by ring))

end
end Cusp.LowTest

import Orders
import Absorption

/-!
# From the local estimates to the two integrated bounds

The density includes χ². The remainder may have either sign and may
contain a divergence. Only its *integral* is bounded from above.
No pointwise control of a commutator by its L² norm is postulated.
-/
open Set MeasureTheory
namespace Cusp.Balances
open Spatial Spatial.Density Orders Absorption
noncomputable section

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {a b t : ℝ} {ι κ : Type*}
  {m : Measure Z} [IsFiniteMeasure m]

/-- z2 is the squared Z-column and s2 the sum of the state squares,
both including χ². The full energy density also contains the geometric terms.
The same constant L applies to every i. -/
structure Upper (m : Measure Z) (S : Finset ι) (β p : ι → ℝ)
    (f : ι → Density Z a b) (J D : Z → ℝ) (t r L err : ℝ) where
  z2 : ι → Z → ℝ
  s2 : ι → Z → ℝ
  rest : ι → Z → ℝ
  zpos : ∀ i ∈ S, ∀ z, 0 ≤ z2 i z
  state : ∀ i ∈ S, ∀ z, z2 i z ≤ s2 i z
  density : ∀ i ∈ S, ∀ z, J z * s2 i z ≤ (f i).val t z
  local_bound : ∀ i ∈ S, ∀ z, (f i).rate t z ≤
    2 * p i * (-D z) * z2 i z + L * s2 i z + rest i z
  integrable : ∀ i ∈ S, Integrable (rest i) m
  total : weighted S β r (fun i => ∫ z, rest i z ∂m) ≤ err

/-- The coefficient of p is not changed by spatial integration or summation. -/
theorem upper {S : Finset ι} {β p : ι → ℝ}
    {f : ι → Density Z a b} {J D : Z → ℝ} {r L err c q : ℝ}
    (u : Upper m S β p f J D t r L err)
    (hm : 0 < r) (hJ : ∀ z, r ≤ J z) (hc : 0 < c) (hq : c ≤ -q)
    (hD : ∀ z, -D z ≤ (1+1/20)*c) (hp : ∀ i ∈ S, 0 ≤ p i) (hL : 0 ≤ L) :
    weighted S β r (fun i => change m (f i) t) ≤
      (∑ i ∈ S, (2*(1+1/20)*p i*(-q/r) + L/r) *
        (r ^ (2 * β i) * mass m (f i) t)) + err := by
  let k (i : ι) := 2*(1+1/20)*p i*(-q/r) + L/r
  have one (i : ι) (hi : i ∈ S) :
      change m (f i) t ≤ k i * mass m (f i) t + ∫ z, u.rest i z ∂m := by
    have ih := (int_val m (f i) t).const_mul (k i)
    have hh := integral_mono (int_rate m (f i) t) (ih.add (u.integrable i hi))
      (fun z => principal hm (hJ z) hc hq (hD z) (hp i hi) hL
        (u.zpos i hi z) (u.state i hi z) (u.density i hi z) (u.local_bound i hi z))
    rw [integral_add' ih (u.integrable i hi), integral_const_mul] at hh
    exact hh
  refine le_trans ?_ (add_le_add le_rfl u.total)
  unfold weighted
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (one i hi) (Real.rpow_nonneg hm.le (2*β i))
  rw [mul_add, mul_left_comm] at h
  exact h

/-- x and y are lengths, so the two central integrals are the actual
squared norms. The source u already includes the norm of the test
multiplier and the numerical factor in the pairing. -/
structure Lower (m : Measure Z) (T : Finset κ) (β : κ → ℝ)
    (g : κ → Density Z a b) (t r c₀ cM A G ν δ D E W : ℝ) where
  x : Z → ℝ
  y : Z → ℝ
  u : Z → ℝ
  rest : Z → ℝ
  ix : Integrable (fun z => x z ^ 2) m
  iy : Integrable (fun z => y z ^ 2) m
  iu : Integrable (fun z => u z ^ 2) m
  ir : Integrable rest m
  local_bound : ∀ z, Orders.combine T β r (fun i => (g i).rate t) z ≤
    -c₀*(x z ^ 2+y z ^ 2) - ν*cM*x z ^ 2 + D*ν*δ*(x z ^ 2+y z ^ 2) +
      A*(x z ^ 2+x z*y z) + x z*u z + rest z
  source : (∫ z, u z ^ 2 ∂m) ≤ G*((∫ z, x z ^ 2 ∂m) + (∫ z, y z ^ 2 ∂m) + E)
  total : (∫ z, rest z ∂m) ≤ W

theorem lower {T : Finset κ} {β : κ → ℝ}
    {g : κ → Density Z a b} {r c₀ cM A G ζ ν δ D E W : ℝ}
    (l : Lower m T β g t r c₀ cM A G ν δ D E W)
    (hc : 0 < c₀) (hζ : 0 < ζ) (hG : 0 < G) :
    (∫ z, Orders.combine T β r (fun i => (g i).rate t) z ∂m) ≤
      (-c₀ + 2*ζ + D*ν*δ)*(Real.sqrt (∫ z, l.y z ^ 2 ∂m))^2 +
      (-ν*cM + cost A G ζ + D*ν*δ)*(Real.sqrt (∫ z, l.x z ^ 2 ∂m))^2 + (W + ζ*E) := by
  have hx : 0 ≤ ∫ z, l.x z ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
  have hy : 0 ≤ ∫ z, l.y z ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
  have hs := l.source
  rw [← Real.sq_sqrt hx, ← Real.sq_sqrt hy] at hs
  apply Absorption.combine hc hζ hG hs l.total
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
  have ih := int_combine m T β r (fun i _ => int_rate m (g i) t)
  have iY := l.iy.const_mul (-c₀ + ζ + D*ν*δ)
  have iX := l.ix.const_mul (-c₀ - ν*cM + A + A^2/(4*ζ) + G/(4*ζ) + D*ν*δ)
  have iU := l.iu.const_mul (ζ/G)
  have h := integral_mono ih (((iY.add iX).add iU).add l.ir)
    (fun z => central hζ hG (l.local_bound z))
  rw [integral_add' ((iY.add iX).add iU) l.ir, integral_add' (iY.add iX) iU,
    integral_add' iY iX, integral_const_mul, integral_const_mul, integral_const_mul] at h
  exact h

end
end Cusp.Balances

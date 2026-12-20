import Mixed
import Orders

/-!
# The last-order remainders

Z,Y,U,V already contain the time weights and the cutoff. Constants from
their square bounds may be moved to the outside coefficient C. The field
R is the signed remainder before multiplication by the time weight. The
term other includes the divergence, so only its integral is estimated.
-/
namespace Cusp.Sources
open MeasureTheory Orders
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
  {J : Ω → ℝ} {r F : ℝ}

/-- Two mixed pairings at a single last-order index. In the first one
only positive time count requires an estimate of Y. The second is the
pairing with the fine commutator remainder. -/
structure Pairings (m : Measure Ω) (J : Ω → ℝ) (p : ℕ) (r F : ℝ) where
  Z : Ω → ℝ
  Y : Ω → ℝ
  U : Ω → ℝ
  V : Ω → ℝ
  mz : AEMeasurable Z m
  iz : Integrable (fun x => J x * Z x ^ 2) m
  hz : (∫ x, J x * Z x ^ 2 ∂m) ≤ F^2
  gain : 0 < p → AEMeasurable Y m ∧ Integrable (fun x => J x * Y x ^ 2) m ∧
    (∫ x, J x * Y x ^ 2 ∂m) ≤ r ^ (3/5 : ℝ) * F^2
  mu : AEMeasurable U m
  mv : AEMeasurable V m
  iu : Integrable (fun x => U x ^ 2) m
  iv : Integrable (fun x => V x ^ 2) m
  hu : (∫ x, U x ^ 2 ∂m) ≤ r⁻¹ * F^2
  hv : (∫ x, V x ^ 2 ∂m) ≤ r ^ (-3/5 : ℝ) * F^2

theorem pair {p : ℕ} {R other : Ω → ℝ} {C B ε w : ℝ}
    (s : Pairings m J p r F) (hm : 0 < r) (h1 : r ≤ 1)
    (hJ : ∀ᵐ x ∂m, r ≤ J x) (hc : 0 ≤ C)
    (ir : Integrable R m) (io : Integrable other m)
    (bound : ∀ᵐ x ∂m, w * R x ≤ C*((p:ℝ)*|s.Z x * s.Y x| + |s.U x * s.V x|) + other x)
    (balance : (∫ x, other x ∂m) ≤ B * (r ^ (-4/5:ℝ)*F^2 + ε^2)) :
    w * (∫ x, R x ∂m) ≤ (C*((p:ℝ)+1)+B) * (r ^ (-4/5:ℝ)*F^2 + ε^2) := by
  obtain ⟨im,hmix⟩ := Mixed.counted_mixed p hm h1 hJ s.mz s.iz s.hz s.gain
  obtain ⟨ie,he⟩ := Mixed.remainder_pairing hm s.mu s.mv s.iu s.iv s.hu s.hv
  have hc' := (im.add ie.abs).const_mul C
  have h := integral_mono_ae (ir.const_mul w) (hc'.add io) bound
  rw [integral_const_mul, integral_add' hc' io, integral_const_mul,
      integral_add' im ie.abs] at h
  apply h.trans
  rw [add_mul (C * _) B]
  apply add_le_add _ balance
  refine (mul_le_mul_of_nonneg_left (add_le_add hmix he) hc).trans ?_
  rw [show C * ((p:ℝ) * r ^ (-4/5:ℝ) * F^2 + r ^ (-4/5:ℝ) * F^2) =
    C*((p:ℝ)+1) * (r ^ (-4/5:ℝ)*F^2) by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ε)) (by positivity)

/-- Gives the field total of Balances.Upper. Counting the number of
indices changes only the coefficient of integrable errors. -/
theorem total {ι : Type*} (S : Finset ι) (β : ι → ℝ) (p : ι → ℕ)
    (s : ∀ i, Pairings m J (p i) r F)
    {R other : ι → Ω → ℝ} {C B : ι → ℝ} {ε A : ℝ}
    (hm : 0 < r) (h1 : r ≤ 1) (hJ : ∀ᵐ x ∂m, r ≤ J x)
    (hc : ∀ i ∈ S, 0 ≤ C i)
    (ir : ∀ i ∈ S, Integrable (R i) m) (io : ∀ i ∈ S, Integrable (other i) m)
    (bound : ∀ i ∈ S, ∀ᵐ x ∂m, r ^ (2*β i)*R i x ≤
      C i*((p i:ℝ)*|(s i).Z x * (s i).Y x| + |(s i).U x * (s i).V x|) + other i x)
    (balance : ∀ i ∈ S, (∫ x, other i x ∂m) ≤ B i * (r ^ (-4/5:ℝ)*F^2 + ε^2))
    (hA : ∑ i ∈ S, (C i*((p i:ℝ)+1)+B i) ≤ A) :
    weighted S β r (fun i => ∫ x, R i x ∂m) ≤ A * (r ^ (-4/5:ℝ)*F^2 + ε^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ r ^ (-4/5:ℝ)*F^2 + ε^2))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i hi => pair (s i) hm h1 hJ (hc i hi)
    (ir i hi) (io i hi) (bound i hi) (balance i hi))
end
end Cusp.Sources

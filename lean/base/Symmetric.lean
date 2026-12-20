import Cell
import LocalEnergy
import Mathlib.Data.Fintype.BigOperators

/-!
# A symmetric column on a period cell

We write the equation as the sum of the principal operators Pᵢ applied
to derivatives of H, with time indexed by none and space by some i.
Testing by the form B gives the symmetric coefficients Aᵢ. The energy
identity is proved first at a point, then for the right derivative of the
cutoff integral. The time coefficient need not be the identity.
-/
namespace Cusp.Symmetric
open Set MeasureTheory LocalEnergy Strip
noncomputable section

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Axis (n : ℕ) := Option (Fin (n+1))
abbrev Domain (n : ℕ) := ℝ × Point n

def line (t : ℝ) (x : Point n) : Axis n → ℝ → Domain n
  | none => fun r => (t+r, x)
  | some i => fun r => (t, x+r • (Pi.single i 1 : Point n))

theorem line_base (t : ℝ) (x : Point n) (i : Axis n) :
    line t x i 0 = (t,x) := by
  cases i <;> simp [line]

variable (H : Domain n → V) (A : Axis n → Domain n → Form V)

def quadratic (i : Axis n) (p : Domain n) := A i p (H p) (H p)
def density (t : ℝ) (x : Point n) := quadratic H A none (t,x)
def rate (t : ℝ) (x : Point n) := sliceDeriv (line t x) none (quadratic H A none)
def flux (t : ℝ) (x : Point n) (i : Fin (n+1)) := quadratic H A (some i) (t,x)

/-- The equation itself is the last field. The other conditions concern
regularity, symmetry and the factorization of the coefficient forms. -/
structure SystemAt (t : ℝ) (x : Point n) (B : Form V)
    (P : Axis n → V →L[ℝ] V) (f : V) : Prop where
  state : ∀ i, DifferentiableAt ℝ (fun s => H (line t x i s)) 0
  coeff : ∀ i, DifferentiableAt ℝ (fun s => A i (line t x i s)) 0
  symm : ∀ i u v, A i (t,x) u v = A i (t,x) v u
  tested : ∀ i u v, A i (t,x) u v = B u (P i v)
  equation : (∑ i, P i (sliceDeriv (line t x) i H)) = f

def production (t : ℝ) (x : Point n) (B : Form V) (f : V) :=
  2 * B (H (t,x)) f + ∑ i, sliceDeriv (line t x) i (A i) (H (t,x)) (H (t,x))

theorem pointwise {t : ℝ} {x : Point n} {B : Form V}
    {P : Axis n → V →L[ℝ] V} {f : V}
    {DP : Point n →L[ℝ] Point n}
    (eq : SystemAt H A t x B P f) (hd : HasFDerivAt (flux H A t) DP x) :
    rate H A t x + Strip.divergence DP = production H A t x B f := by
  have h := LocalEnergy.basic Finset.univ (t,x) (line t x) H A B P f
    (fun i _ => line_base t x i) (fun i _ => eq.state i)
    (fun i _ => eq.coeff i) (fun i _ => eq.symm i) (fun i _ => eq.tested i) eq.equation
  rw [Fintype.sum_option] at h
  unfold Strip.divergence
  rw [← spatial_trace hd]
  exact h

/-- A genuine time derivative of the integral follows from the vector
equation on a time slice, with equality of the fluxes on opposite faces.
No balance for an integral or a quadratic expression is assumed. -/
theorem cutoff {t₀ t₁ t : ℝ} {a b : Point n} {j : Fin (n+1)}
    {χ χ' : ℝ → ℝ}
    (B : Point n → Form V) (P : Point n → Axis n → V →L[ℝ] V) (f : Point n → V)
    (DP : Point n → Point n →L[ℝ] Point n)
    (reg : Cell.Regular t₀ t₁ a b (density H A) (rate H A))
    (ht : t ∈ Ico t₀ t₁) (hab : a ≤ b) (ha : χ (a j) = 0) (hb : χ (b j) = 0)
    (hχ : ∀ u ∈ Icc (a j) (b j), HasDerivAt χ (χ' u) u)
    (hcχ : ContinuousOn χ' (Icc (a j) (b j)))
    (hd : ∀ x ∈ Icc a b, HasFDerivAt (flux H A t) (DP x) x)
    (hp : TransversePeriodic a b j (flux H A t))
    (hs : ContinuousOn (fun x => production H A t x (B x) (f x)) (Icc a b))
    (eq : ∀ x ∈ Icc a b, SystemAt H A t x (B x) (P x) (f x)) :
    HasDerivWithinAt (fun u => ∫ x in Icc a b, χ (x j) ^ 2 * density H A u x)
      ((∫ x in Icc a b, χ (x j) ^ 2 * production H A t x (B x) (f x)) +
        ∫ x in Icc a b, 2 * χ (x j) * χ' (x j) * flux H A t x j) (Ici t) t :=
  Cell.right_balance reg ht hab ha hb hχ hcχ hd hp hs
    (fun x hx => pointwise H A (eq x hx) (hd x hx))

end
end Cusp.Symmetric

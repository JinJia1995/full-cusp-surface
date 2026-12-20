import CartesianCusp

/-!
# The Cartesian Cauchy problem in terms of the physical matrices

The longitudinal matrix A and the transverse matrices D determine the
system. Choosing a characteristic branch does not change the equation,
the local Cauchy theory or the class of competing smooth solutions.
-/

namespace Cusp.Cartesian

open Set
open scoped ContDiff
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def equation (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (U : Space n → E) (x : Space n) : Prop :=
  fderiv ℝ U x (e none) + A (U x) (fderiv ℝ U x (e (some 0))) +
    (∑ i : Fin n, D i (U x) (fderiv ℝ U x (e (some i.succ)))) = 0

/-- Every smooth periodic competitor agrees with U on its closed time
interval, and that interval ends strictly before T. -/
def maximal (period : Fin n → ℝ) (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (Ω : Set E) (g : Space n → E) (T : ℝ) (U : Space n → E) : Prop :=
  ∀ q : ℝ, 0 ≤ q → ∀ V : Space n → E,
    (∀ x, time n x = 0 → V x = g x) →
    (∀ j, Function.Periodic V (period j • e (some j.succ))) →
    (∀ x, time n x ∈ Icc 0 q → V x ∈ Ω ∧ ContDiffAt ℝ ∞ V x ∧ equation A D V x) →
    q < T ∧ ∀ x, time n x ∈ Icc 0 q → U x = V x

/-- Only D enters the Cauchy problem. The remaining fields are unused. -/
def directions (D : Fin n → E → E →L[ℝ] E) : Normal.Symbols (Fin n) E where
  R := 0
  Λ := 0
  M := 0
  D := D
  ℓ := 0

variable {R : ℝ}

def localTheory (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E) (Ω : Set E) (f : ℝ → E) : Prop :=
  Reg.CauchyTheory (axes hr period hp) (directions D) A Ω
    (cylinderVolume hr period hp) (f ∘ longitudinal n)

def localDependence (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E) (Ω : Set E) (f : ℝ → E) : Prop :=
  Reg.ContinuousDependence (axes hr period hp) (directions D) A
    (cylinderVolume hr period hp) (f ∘ longitudinal n) Ω

variable {period : Fin n → ℝ} {hr : 0 < R} {hp : ∀ i, 0 < period i}
  {b : Normal.Symbols (Fin n) E} {A : E → E →L[ℝ] E} {Ω : Set E} {f : ℝ → E}

theorem physical_maximal {g U : Space n → E} {T : ℝ}
    (life : Reg.SmoothLifespan (axes hr period hp) b A Ω g T U) :
    maximal period A b.D Ω g T U := by
  intro q hq V trace periodic sol
  apply life.2 q hq V
  let ax := axes hr period hp
  refine ⟨fun z => trace _ (ax.cylinder_coord 0 z).1, ?_, ?_⟩
  · intro j
    rw [axes_period]
    exact periodic j
  · intro t ht z
    apply sol
    rwa [(ax.cylinder_coord t z).1]

theorem localTheory.apply (h : localTheory hr period hp A b.D Ω f) :
    Reg.CauchyTheory (axes hr period hp) b A Ω (cylinderVolume hr period hp)
      (f ∘ longitudinal n) := by
  unfold localTheory at h
  refine ⟨h.unique, ?_⟩
  intro G H ho sub compact inside C hC
  obtain ⟨r, pos, J, hJ, safe, B, solve⟩ := h.solve G H ho sub compact inside C hC
  refine ⟨r, pos, J, hJ, safe, B, ?_⟩
  intro s g smooth periodic bound
  obtain ⟨U, step⟩ := solve s g smooth periodic bound
  exact ⟨U, step.smooth, step.per, step.trace, step.equation, step.bounded, step.energy⟩

theorem localDependence.apply (h : localDependence hr period hp A b.D Ω f) :
    Reg.ContinuousDependence (axes hr period hp) b A (cylinderVolume hr period hp)
      (f ∘ longitudinal n) Ω :=
  h

end
end Cusp.Cartesian

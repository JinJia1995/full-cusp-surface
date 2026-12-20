import PlaneCell

/-!
# Cartesian coordinates on a cylinder

The index none denotes time. Among the spatial indices, zero is the
longitudinal direction and the successors are transverse. The longitudinal
half-width and all transverse periods may be chosen independently.
-/
namespace Cusp.Cartesian
open Strip SimpleWave
noncomputable section

abbrev Index (n : ℕ) := Option (Fin (n+1))
abbrev Space (n : ℕ) := Index n → ℝ

variable {n : ℕ}

def e (i : Index n) : Space n := Pi.single i 1

def time (n : ℕ) : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj none

def longitudinal (n : ℕ) : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj (some 0)

def lower (R : ℝ) : Point n := Fin.cases (-R) (fun _ => 0)

def upper (R : ℝ) (period : Fin n → ℝ) : Point n := Fin.cases R period

def spatial (n : ℕ) : Point n →L[ℝ] Space n :=
  ContinuousLinearMap.pi (φ := fun _ : Index n => ℝ) (fun
    | none => 0
    | some i => ContinuousLinearMap.proj i)

@[simp] theorem spatial_none (z : Point n) : spatial n z none = 0 := rfl

@[simp] theorem spatial_some (z : Point n) (i : Fin (n+1)) : spatial n z (some i) = z i := rfl

theorem spatial_single (i : Fin (n+1)) : spatial n (Pi.single i 1) = e (some i) := by
  funext j
  cases j with
  | none => simp [e]
  | some j =>
    by_cases h : j = i
    · subst j
      simp [e]
    · simp [e,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (mt Option.some.inj h)]

variable {R : ℝ}

/-- A common lower bound for the widths is the minimum of R/2 and
the lengths of the finitely many spatial sides. -/
def axes (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i) :
    Axes e none (some 0) (fun i : Fin n => some i.succ) (time n) (longitudinal n)
      (lower R) (upper R period) R := by
  let side := fun i => upper R period i - lower R i
  have pos (i) : 0 < side i := by
    cases i using Fin.cases with
    | zero =>
      change 0 < R - -R
      exact sub_pos.mpr (neg_lt_self hr)
    | succ i =>
      change 0 < period i - 0
      exact sub_pos.mpr (hp i)
  let width := Finset.univ.inf' Finset.univ_nonempty side
  have hwidth : 0 < width :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => pos i
  refine {
    k := 0
    j := Fin.succ
    L := spatial n
    time := ?_
    fixed := ?_
    horizontal := fun _ => rfl
    read := fun _ => rfl
    normal := spatial_single _
    transverse := fun i => spatial_single i.succ
    distinct := Fin.succ_ne_zero
    full := ?_
    dirs := ?_
    left := rfl
    right := rfl
    width := min (R/2) width
    positive := lt_min (half_pos hr) hwidth
    narrow := min_le_left _ _
    fits := fun i => (min_le_right _ _).trans (Finset.inf'_le side (Finset.mem_univ i)) }
  · simp [time,e]
  · simp [longitudinal,e]
  · intro i
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i,rfl⟩
  · intro i hi
    cases i with
    | none => exact (hi rfl).elim
    | some j =>
      cases j using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j,rfl⟩

variable (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)

@[simp] theorem axes_k : (axes hr period hp).k = 0 := rfl

@[simp] theorem axes_j : (axes hr period hp).j = Fin.succ := rfl

@[simp] theorem axes_L : (axes hr period hp).L = spatial n := rfl

theorem axes_inj : Function.Injective (axes hr period hp).j := Fin.succ_injective n

theorem axes_L_inj : Function.Injective (axes hr period hp).L := by
  intro u v h
  exact funext fun i => congrFun h (some i)

theorem axes_span :
    ∀ x, ∃ w, x = Axes.origin e none (time n x) + (axes hr period hp).L w := by
  intro x
  refine ⟨fun i => x (some i),?_⟩
  funext j
  cases j with
  | none => simp [Axes.origin,e,time]
  | some i => simp [Axes.origin,e]

@[simp] theorem axes_period (i : Fin n) :
    (axes hr period hp).period i = period i • e (some i.succ) := by
  rw [Axes.period,axes_j,axes_L,spatial_single]
  simp only [upper,lower,Fin.cases_succ,sub_zero]

end
end Cusp.Cartesian

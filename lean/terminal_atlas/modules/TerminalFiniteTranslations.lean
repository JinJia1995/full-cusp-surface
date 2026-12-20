import CartesianAxes
import Cylinder
import Mathlib.Algebra.Order.Floor.Ring

namespace Cusp.Cartesian

open Set SimpleWave Strip
open scoped BigOperators

/-- Translation by an integral number of transverse periods. -/
def latticeShift {n : ℕ} (period : Fin n → ℝ) (m : Fin n → ℤ) : Space n :=
  ∑ i, m i • (period i • e (some i.succ))

theorem latticeShift_periodic {n : ℕ} {E : Type*} {V : Space n → E}
    {R : ℝ} (hr : 0 < R) {period : Fin n → ℝ} (hp : ∀ i, 0 < period i)
    (per : ∀ i, Function.Periodic V ((axes hr period hp).period i)) (m : Fin n → ℤ) :
    Function.Periodic V (latticeShift period m) := by
  unfold latticeShift
  refine Finset.sum_induction _ (Function.Periodic V) (fun _ _ a b => a.add_period b) ?_ ?_
  · exact fun p => congrArg V (add_zero p)
  · intro i _
    exact ((axes_period hr period hp i) ▸ per i).zsmul _

@[simp] theorem latticeShift_time {n : ℕ} (period : Fin n → ℝ) (m : Fin n → ℤ) :
    latticeShift period m none = 0 := by
  simp [latticeShift, e, Finset.sum_apply]

@[simp] theorem latticeShift_longitudinal {n : ℕ} (period : Fin n → ℝ) (m : Fin n → ℤ) :
    latticeShift period m (some 0) = 0 := by
  simp [latticeShift, e, Finset.sum_apply, Fin.succ_ne_zero, Ne.symm]

@[simp] theorem latticeShift_transverse {n : ℕ} (period : Fin n → ℝ) (m : Fin n → ℤ)
    (i : Fin n) :
    latticeShift period m (some i.succ) = (m i : ℝ) * period i := by
  classical
  unfold latticeShift
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [e]
  · intro j _ hji
    simp [e,Pi.single_eq_of_ne (show (some i.succ : Index n) ≠ some j.succ from
      fun h => hji (Fin.succ_injective n ((Option.some.inj h).symm)))]
  · simp

/-- On a bounded transverse box only finitely many period shifts are needed
to reduce every point to a representative. This includes all period seams. -/
theorem finite_lattice_representatives {n : ℕ} {R : ℝ} (hr : 0 < R)
    (period : Fin n → ℝ) (hp : ∀ i, 0 < period i) (M : ℝ) :
    ∃ S : Finset (Fin n → ℤ), ∀ x : Space n, (∀ i : Fin n, |x (some i.succ)| ≤ M) →
      ∃ m ∈ S, ∃ z : Icc (lower R) (upper R period),
        x = (axes hr period hp).cylinder (time n x) (longitudinal n x,z) +
          latticeShift period m := by
  classical
  let B : Fin n → Finset ℤ := fun i =>
    Finset.Icc ⌊(-M)/(period i)⌋ ⌊M/(period i)⌋
  let S := Finset.univ.pi (fun i : Fin n => B i)
  let extend (m : ∀ i ∈ (Finset.univ : Finset (Fin n)), ℤ) : Fin n → ℤ :=
    fun i => m i (Finset.mem_univ i)
  refine ⟨S.image extend,?_⟩
  intro x hx
  let m : Fin n → ℤ := fun i => ⌊x (some i.succ)/(period i)⌋
  let mp : ∀ i ∈ (Finset.univ : Finset (Fin n)), ℤ := fun i _ => m i
  have hm : mp ∈ S := by
    apply Finset.mem_pi.mpr
    intro i hi
    have h := abs_le.mp (hx i)
    exact Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right h.1 (hp i).le),
       Int.floor_mono (div_le_div_of_nonneg_right h.2 (hp i).le)⟩
  let z0 : Point n := Fin.cases 0 (fun i => x (some i.succ) - (m i : ℝ)*(period i))
  have hz : z0 ∈ Icc (lower R) (upper R period) := by
    constructor <;> intro i <;> cases i using Fin.cases
    · exact neg_nonpos.mpr hr.le
    · next i =>
      exact sub_nonneg.mpr ((le_div_iff₀ (hp i)).mp (Int.floor_le _))
    · exact hr.le
    · next i =>
      have right := (div_lt_iff₀ (hp i)).mp (Int.lt_floor_add_one (x (some i.succ)/(period i)))
      change x (some i.succ) - (m i : ℝ)*period i ≤ period i
      rw [add_mul,one_mul] at right
      exact (sub_le_iff_le_add.mpr (by linarith only [right]))
  let z : Icc (lower R) (upper R period) := ⟨z0,hz⟩
  refine ⟨m,Finset.mem_image.mpr ⟨mp,hm,rfl⟩,z,?_⟩
  funext j
  cases j with
  | none => simp [Axes.cylinder,Axes.labelLine,Axes.point,Axes.origin,time,e]
  | some j =>
    cases j using Fin.cases
    · simp [Axes.cylinder,Axes.labelLine,Axes.point,Axes.origin,longitudinal,e,z,z0]
    · next i =>
      simp [Axes.cylinder,Axes.labelLine,Axes.point,Axes.origin,e,z,z0,Fin.succ_ne_zero]

end Cusp.Cartesian

#print axioms Cusp.Cartesian.finite_lattice_representatives

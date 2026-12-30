import MHDFourCusp.GeneralJetCoefficients

/-!
# Predicted times and positions from the physical data

Each datum produces the same four profiles for every subsequent
localization argument. The full tuple agrees with the example when
specialized to its background and initial perturbation.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open scoped ContDiff

variable {b : ℝ} {φ : ℝ → State} {a τ : Family → ℝ}

private theorem constant_jet (h : PlaneProfile φ) (n : ℕ) :
    Continuous (jet (φ := fun _ : Unit => φ) (fun _ => h) n) :=
  continuous_const (y := jet (φ := fun _ : Unit => φ) (fun _ => h) n ())

theorem B_smooth (hb : b ∈ fields) (h : PlaneProfile φ) (i : Family) :
    ContDiff ℝ ∞ (B b φ i) :=
  (B_jets (b := fun _ : Unit => b) (fun _ => hb) continuous_const
    (φ := fun _ => φ) (profile_jets (fun _ => h) (constant_jet h)) i).1 ()

theorem Q_smooth (hb : b ∈ fields) (h : PlaneProfile φ) (i : Family) :
    ContDiff ℝ ∞ (Q b φ i) := by
  obtain ⟨D,_,hs⟩ := support_radius h
  exact (Q_jets (b := fun _ : Unit => b) (fun _ => hb) continuous_const
    (φ := fun _ => φ) (fun _ => h) (constant_jet h) (fun _ => hs) i).1 ()

def timingData (hb : b ∈ fields) (h : InitialTest (background b) φ a τ)
    (i : Family) : Localization.Profile :=
  Localization.fromData h i
    ((B_smooth hb h.profile i).of_le (by simp)) ((Q_smooth hb h.profile i).of_le (by simp))

theorem timingData_k (hb : b ∈ fields) (h : InitialTest (background b) φ a τ)
    (i : Family) : (timingData hb h i).k = rate b φ i :=
  (rate_at (a := a) i (h.strict i)).symm

theorem timingData_τ (hb : b ∈ fields) (h : InitialTest (background b) φ a τ)
    (i : Family) : (timingData hb h i).τ = arrival b φ i := by
  rw [arrival,rate_at (a := a) i (h.strict i)]
  exact h.time i

theorem timingData_σ (hb : b ∈ fields) (h : InitialTest (background b) φ a τ)
    (i : Family) : (timingData hb h i).σ =
      τ i * B b φ i (a i) + τ i ^ 2 * Q b φ i (a i) := rfl

theorem timingData_ξ (hb : b ∈ fields) (h : InitialTest (background b) φ a τ)
    (i : Family) : (timingData hb h i).ξ =
      a i + τ i * (genuine i (background b) * projection b φ i (a i)) := rfl

theorem timingData_time (hb : b ∈ fields) (h : InitialTest (background b) φ a τ)
    (i : Family) (ε : ℝ) :
    (timingData hb h i).time ε =
      τ i / ε + (τ i * B b φ i (a i) + τ i ^ 2 * Q b φ i (a i)) := rfl

theorem timingData_position (hb : b ∈ fields) (h : InitialTest (background b) φ a τ)
    (i : Family) (ε : ℝ) :
    (timingData hb h i).position ε =
      c b i * (timingData hb h i).time ε +
        (a i + τ i * (genuine i (background b) * projection b φ i (a i))) := rfl

@[simp] theorem c_one (i : Family) : c 1 i = i.c := by
  rw [c,background_one,eigenvalue_rest]

@[simp] theorem projection_one (i : Family) : projection 1 profile i = projected i := by
  funext x
  rw [projection,background_one]
  rfl

@[simp] theorem overlap_one (i j k : Family) :
    overlap 1 profile i j k = Linearized.overlap i j k := by
  funext a s
  rw [overlap_eq,Linearized.overlap_eq,projection_one,projection_one,c_one,c_one,c_one]

@[simp] theorem B_one (i : Family) : B 1 profile i = Linearized.B i := by
  funext a
  simp only [B,Linearized.B,background_one,c_one,projection_one]

@[simp] theorem V₂_one (i : Family) : V₂ 1 profile i = Linearized.V₂ i := by
  funext a
  simp only [V₂,Linearized.V₂,initialShift,Linearized.initialShift,background_one,overlap_one]

@[simp] theorem Q_one (i : Family) : Q 1 profile i = Linearized.Q i := by
  funext a
  simp only [Q,Linearized.Q,background_one,projection_one,V₂_one]

theorem example_test : InitialTest (background 1) profile firstLabel Family.τ := by
  rw [background_one]
  exact initial_test

theorem timingData_one (i : Family) :
    timingData one_mem_fields example_test i = Linearized.timingData i := by
  unfold timingData Linearized.timingData Localization.fromData
  rw [Localization.Profile.mk.injEq]
  simp [background_one,B_one,Q_one]

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.timingData_one

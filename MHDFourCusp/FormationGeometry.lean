import MHDFourCusp.TiltedRestart27Surface

/-!
# Quantitative geometry of the four actual graphs

Time order is stated with attained extrema on the torus. The
separation holds at distinct transverse points as well. The common
plane reference gives a C¹⁰ bound between any two data in the ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8300
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology
open FullCover (Angles)
open FullAtlas (event)
open PressureEnergy (Point)
open Linearized (timingData)
open MHDFourCusp.Cauchy (SurfaceData OrderedEvents TorusPeriodic)
open scoped ContDiff

def normTen (f : Angles → ℝ) : ℝ :=
  ∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j f z‖

def Expansion (i : Family) (ε B τ x : ℝ) (T X : Angles → ℝ) : Prop :=
  let eT := fun y => T y - (i.τ/ε + (timingData i).σ)
  let eX := fun y => X y - (i.c*T y + (timingData i).ξ)
  ContDiff ℝ 10 T ∧ ContDiff ℝ 10 X ∧
  (∀ j z, X (Terminal.turn j z) = X z) ∧
  (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
    ‖iteratedFDeriv ℝ j eT z‖ ≤ B*ε ∧ ‖iteratedFDeriv ℝ j eX z‖ ≤ B*ε) ∧
  normTen eT + normTen eX ≤ 22*B*ε ∧
  (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
    ‖iteratedFDeriv ℝ j (fun y => T y-τ) z‖ ≤ ε^16 ∧
    ‖iteratedFDeriv ℝ j (fun y => X y-x) z‖ ≤ ε^16) ∧
  normTen (fun y => T y-τ) + normTen (fun y => X y-x) ≤ ε^2

def surface (T X : SurfaceData) (i : Family) : Set Point :=
  Set.range fun z => event (T i z) (X i z) z

def Ordered (T X : SurfaceData) : Prop :=
  OrderedEvents T X ∧
  (∀ i j : Family, i.index < j.index → ∃ y z,
    (∀ w, T j w ≤ T j z) ∧ T j z < T i y ∧ (∀ w, T i y ≤ T i w)) ∧
  (∀ i j : Family, i.index < j.index → ∀ y z, X i y < X j z) ∧
  Pairwise (fun i j => Disjoint (surface T X i) (surface T X j))

theorem ordered {T X : SurfaceData} (h : OrderedEvents T X)
    (per : ∀ i, TorusPeriodic (T i)) (reg : ∀ i, ContDiff ℝ 10 (T i)) :
    Ordered T X := by
  have less (i j : Family) (hij : i.index < j.index) (y z : Angles) : X i y < X j z := by
    have gap := h.1 i j hij y z
    linarith only [h.2 i j hij y z,gap]
  have neq (i j : Family) (hij : i ≠ j) (y z : Angles) : X i y ≠ X j z := by
    have diff : i.index ≠ j.index := fun eq => hij (Family.index_injective eq)
    rcases lt_or_gt_of_ne diff with lt | gt
    · exact (less i j lt y z).ne
    · exact (less j i gt z y).ne'
  refine ⟨h,fun i j hij => h.1.separate hij per (fun a => (reg a).continuous),less,?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨y,rfl⟩ ⟨z,eq⟩
  apply neq i j hij y z
  simpa only [FullAtlas.long_event] using congrArg (Cartesian.longitudinal 2) eq.symm

variable {i : Family} {ε B τ x : ℝ} {T X S Y : Angles → ℝ}

theorem Expansion.periodic (h : Expansion i ε B τ x T X) : TorusPeriodic X := by
  intro j z
  have eq : (Pi.single j (2*Real.pi) : Angles) =
      (2*Real.pi) • (Pi.single j 1 : Angles) := by
    funext a
    by_cases e : a = j
    · subst a
      simp
    · simp [Pi.single_apply,e,Ne.symm e]
  rw [eq]
  exact h.2.2.1 j z

theorem Expansion.distance (h : Expansion i ε B τ x T X) (z : Angles) :
    |T z-τ| ≤ ε^16 ∧ |X z-x| ≤ ε^16 := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
    h.2.2.2.2.2.1 z 0 (by decide)

private theorem diff_bound {c : ℝ} (hT : ContDiff ℝ 10 T) (hS : ContDiff ℝ 10 S)
    (dT : ∀ z : Angles, ∀ j : ℕ, j ≤ 10 → ‖iteratedFDeriv ℝ j (fun y => T y-c) z‖ ≤ ε^16)
    (dS : ∀ z : Angles, ∀ j : ℕ, j ≤ 10 → ‖iteratedFDeriv ℝ j (fun y => S y-c) z‖ ≤ ε^16) :
    normTen (fun y => T y-S y) ≤ 11*(2*ε^16) := by
  let f := fun y => T y-c
  let g := fun y => S y-c
  have eq : (fun y => T y-S y) = f + -g := by
    funext y
    simp only [f,g,Pi.add_apply,Pi.neg_apply]
    ring
  rw [eq,normTen]
  calc
    _ ≤ ∑ _ ∈ Finset.range 11, 2*ε^16 := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have le : j ≤ 10 := Finset.mem_range_succ_iff.mp hj
      have le' : (j : WithTop ℕ∞) ≤ 10 := by exact_mod_cast le
      have sf : ContDiff ℝ j f := (hT.sub contDiff_const).of_le le'
      have sg : ContDiff ℝ j g := (hS.sub contDiff_const).of_le le'
      apply ciSup_le
      intro z
      rw [iteratedFDeriv_add_apply (f := f) (g := -g) sf.contDiffAt sg.neg.contDiffAt,iteratedFDeriv_neg_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg,two_mul]
      exact add_le_add (dT _ _ le) (dS _ _ le)
    _ = _ := by simp

theorem Expansion.pair (h : Expansion i ε B τ x T X) (g : Expansion i ε B τ x S Y) :
    normTen (fun y => T y-S y) + normTen (fun y => X y-Y y) ≤ 44*ε^16 := by
  have a := diff_bound h.1 g.1 (c := τ) (ε := ε)
    (fun z j hj => (h.2.2.2.2.2.1 z j hj).1) (fun z j hj => (g.2.2.2.2.2.1 z j hj).1)
  have b := diff_bound h.2.1 g.2.1 (c := x) (ε := ε)
    (fun z j hj => (h.2.2.2.2.2.1 z j hj).2) (fun z j hj => (g.2.2.2.2.2.1 z j hj).2)
  exact (add_le_add a b).trans_eq (by ring)

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.ordered
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.Expansion.pair

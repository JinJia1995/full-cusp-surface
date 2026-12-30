import MHDFourCusp.TiltedChartEntryWords
import MHDFourCusp.TiltedChartSourceGerm
import MHDFourCusp.TiltedChartAngularTaylor
import MHDFourCusp.TiltedChartLift

/-!
# Physical words at an arbitrary representative of the torus

The lift is locally (in fact globally for a fixed choice of translation)
a permutation of coordinates followed by translation. Each derivative
letter is therefore exactly one Cartesian letter, with no loss and no
derivatives of the operation choosing a representative.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology
open FullSine (X et ea ey)
open FullCover (Angles)
open PressureRows (Chart Axis dy)
open Divergence (dt)

/-- Time, the two angles and the normal label, put in Cartesian order. -/
def toCartesian : X ≃L[ℝ] Point :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v j => Option.elim j v.1 (Fin.cases v.2.2 v.2.1)
      invFun := fun x => (x none,(fun j : Fin 2 => x (some j.succ)),x (some 0))
      left_inv := by intro x; rfl
      right_inv := by
        intro x
        funext j
        cases j with
        | none => rfl
        | some j => cases j using Fin.cases <;> rfl
      map_add' := by
        intro x y
        funext j
        cases j with
        | none => rfl
        | some j => cases j using Fin.cases <;> rfl
      map_smul' := by
        intro r x
        funext j
        cases j with
        | none => rfl
        | some j => cases j using Fin.cases <;> rfl }

def readAt (b : Point) (f : Point → ℝ) (v : X) := f (toCartesian v + b)

private theorem read_letter (b : Point) (f : Point → ℝ) {d : X} {j : Index}
    (h : toCartesian d = Cartesian.e j) :
    History.along d (readAt b f) = readAt b (step j f) := by
  funext v
  change fderiv ℝ ((fun x => f (x+b)) ∘ toCartesian) v d = _
  rw [toCartesian.comp_right_fderiv,ContinuousLinearMap.comp_apply,
    fderiv_comp_add_right]
  exact congrArg (fderiv ℝ f (toCartesian v + b)) h

theorem read_time (b : Point) (f : Point → ℝ) :
    History.along et (readAt b f) = readAt b (step none f) := by
  apply read_letter
  funext j
  cases j with
  | none => simp [toCartesian,et,Cartesian.e]
  | some j => cases j using Fin.cases <;> simp [toCartesian,et,Cartesian.e]

theorem read_normal (b : Point) (f : Point → ℝ) :
    History.along ea (readAt b f) = readAt b (step (some 0) f) := by
  apply read_letter
  funext j
  cases j with
  | none => simp [toCartesian,ea,Cartesian.e]
  | some j => cases j using Fin.cases <;> simp [toCartesian,ea,Cartesian.e,Pi.single_apply]

theorem read_angle (b : Point) (f : Point → ℝ) (j : Fin 2) :
    History.along (ey j) (readAt b f) = readAt b (step (some j.succ) f) := by
  apply read_letter
  funext k
  cases k with
  | none => simp [toCartesian,ey,Cartesian.e]
  | some k => cases k using Fin.cases <;> simp [toCartesian,ey,Cartesian.e,Pi.single_apply]

theorem lifted_reindex {q : Chart} {a b : Strip.Point 2} {t₀ l : ℝ}
    (per : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j))
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (θ : Angles) (hl : l ∈ Icc (a 0) (b 0)) :
    ∃ y : Icc a b, ∃ c : Point, toCartesian (0,θ,l) + c = atLabel t₀ y ∧
      liftedSpacing q t₀ = readAt c q.J := by
  obtain ⟨y,hy,hzero,hcos⟩ := History.angle_label lo up θ (z := (0,0))
    (by norm_num [FullLeaves.Well.inWell]) hl
  have sin (j : Fin 2) : Real.sin (y.val j.succ - θ j) = 0 := by
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨congrArg Prod.fst hzero,congrArg Prod.snd hzero⟩
  let c := atLabel t₀ y - toCartesian (0,θ,l)
  refine ⟨y,c,add_sub_cancel _ _,?_⟩
  funext x
  let labels : Strip.Point 2 := Fin.cases x.2.2 (fun j => x.2.1 j + (y.val j.succ - θ j))
  have arg (j : Fin 2) : labels j.succ - x.2.1 j = y.val j.succ - θ j := by
    simp [labels]
  have eq := liftedSpacing_eq q t₀ per x.2.1 labels
    (fun j => by rw [arg]; exact hcos j) x.1
  simp only [arg,sin,Real.arcsin_zero,add_zero] at eq
  have label : labels 0 = x.2.2 := rfl
  rw [label] at eq
  refine eq.trans (congrArg q.J ?_)
  funext j
  cases j with
  | none => simp [c,atLabel,dt,Cartesian.e,toCartesian,add_comm]
  | some j =>
    cases j using Fin.cases <;> simp [c,atLabel,dt,Cartesian.e,toCartesian,labels,hy]

theorem EntryWords.read {q : Chart} {c : Point} {v : X} {A E : ℝ}
    (h : EntryWords q (toCartesian v + c) A E) :
    History.AngularEntry (readAt c q.J) v A E := by
  have pair (j : Fin 2) (k : Index) :
      History.EntryPair (readAt c (step k (step (some j.succ) q.J))) v E :=
    ⟨h.angles j [k] (by simp),by rw [read_time]; exact h.angles j [k,none] le_rfl⟩
  constructor
  · intro j
    rw [read_angle]
    exact h.angles j [] (by decide)
  · rw [read_time,read_time]
    exact h.ordinary [none,none] le_rfl
  · rw [read_normal,read_time]
    exact h.ordinary [some 0,none] le_rfl
  · intro j
    rw [read_angle,read_time]
    exact pair _ _
  · intro j
    rw [read_angle,read_normal]
    exact pair _ _
  · intro j k
    rw [read_angle,read_angle]
    exact pair _ _

/-- Only the original physical graph on the entrance cell is tested.
The estimates apply to every angular representative, even at a seam. -/
theorem Trial.angular_entry {P : FullBoundary.Problem 2 State} {u : FullBoundary.Development P}
    {q₀ : Chart} {a b : Strip.Point 2} {g : Icc a b → ℝ} {w : Budget}
    {i : Family} {t₀ ε A E : ℝ} (d : Trial u q₀ t₀ i ε g w)
    (per : ∀ j : Axis, Function.Periodic d.q.Φ ((2*Real.pi) • dy j))
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (smooth : ∀ y : Icc a b, Smooth q₀ (atLabel t₀ y))
    (field : ∀ y : Icc a b, q₀.u =ᶠ[𝓝 (q₀.graph (atLabel t₀ y))] u.sol)
    (words : ∀ y : Icc a b, EntryWords q₀ (atLabel t₀ y) A E)
    (θ : Angles) (l : ℝ) (hl : l ∈ Icc (a 0) (b 0)) :
    History.AngularEntry (liftedSpacing d.q t₀) (0,θ,l) A E := by
  obtain ⟨y,c,base,eq⟩ := lifted_reindex (t₀ := t₀) per lo up θ hl
  have src : EntryWords q₀ (toCartesian (0,θ,l)+c) A E := by rw [base]; exact words y
  apply src.read.congr
  rw [eq]
  have near : Tendsto (fun v : X => toCartesian v + c) (𝓝 (0,θ,l)) (𝓝 (atLabel t₀ y)) := by
    rw [← base]
    exact (toCartesian.continuous.add continuous_const).continuousAt
  exact (d.source_germ y (smooth y) (field y)).symm.comp_tendsto near

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Trial.angular_entry

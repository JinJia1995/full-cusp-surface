import MHDFourCusp.CollarJetAlgebra
import MHDFourCusp.PressureSmoothPacked

/-!
# Scaled jets and the physical pullback operator

The scale is constant on a sample, not a function differentiated along
a word. After a change of scale each application of the pressure vector
field costs just one inverse length. No compactness of the set of
samples, or bound on the values of the pressure positions, is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open PressureRows (Chart D db HasD)
open Ordinary (Bound SmoothJetBound)
open scoped ContDiff

variable {E S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Point → E} {x : Point} {a r : ℝ}

def zoom (x : Point) (r : ℝ) (y : Point) := x + r • y

theorem zoom_smooth (x : Point) (r : ℝ) : ContDiff ℝ ∞ (zoom x r) :=
  contDiff_const.add (contDiff_const.smul contDiff_id)

@[simp] theorem zoom_zero (x : Point) (r : ℝ) : zoom x r 0 = x := by simp [zoom]

theorem zoom_step (hf : ContDiffAt ℝ ∞ f x) (a r : ℝ) (i : Index) :
    step i (fun y => a • f (zoom x r y)) =ᶠ[𝓝 0]
      (fun y => (a*r) • step i f (zoom x r y)) := by
  have tend : Tendsto (zoom x r) (𝓝 0) (𝓝 x) := by
    simpa only [zoom_zero] using (zoom_smooth x r).continuous.continuousAt (x := 0) |>.tendsto
  have near : ∀ᶠ v in 𝓝 x, DifferentiableAt ℝ f v :=
    ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl
  filter_upwards [tend.eventually near] with y hy
  let v := Cartesian.e i
  have idD : HasD y v id v := ⟨differentiableAt_id,by simp [D]⟩
  have inner : HasD y v (zoom x r) (r • v) :=
    ((HasD.const y v x).add ((HasD.const y v r).smul idD)).change (by simp)
  have eq := (HasD.const y v a).smul ((HasD.eval hy (r • v)).comp inner)
  exact eq.value.trans (by simp [D,step,Chain.directional,v,smul_smul])

theorem zoom_word (hf : ContDiffAt ℝ ∞ f x) (a r : ℝ) (α : Word) :
    jet α (fun y => a • f (zoom x r y)) 0 = (a*r^α.length) • jet α f x := by
  induction α generalizing f a with
  | nil =>
    change a • f (zoom x r 0) = (a*r^0) • f x
    rw [zoom_zero,pow_zero,mul_one]
  | cons i α ih =>
    rw [jet_cons,(jet_congr (zoom_step hf a r i) α).eq_of_nhds,
      ih (step_smooth hf i),jet_cons,List.length_cons,pow_succ']
    simp only [mul_assoc]

/-- Physical units can vary between samples. The left factor scales
the value and the right factor scales the coordinates. -/
def Scaled (x : S → Point) (a r : S → ℝ) (N : ℕ) (F : S → Point → E) :=
  SmoothJetBound (fun _ : S => (0:Point)) N
    (fun p y => a p • F p (zoom (x p) (r p) y))

variable {X : S → Point} {A R : S → ℝ} {N : ℕ} {F : S → Point → E} {g : S → Chart}

theorem scaled_of_words (hs : ∀ p, ContDiffAt ℝ ∞ (F p) (X p))
    (h : ∀ α : Word, α.length ≤ N →
      Bound (fun p => (A p * R p ^ α.length) • jet α (F p) (X p))) :
    Scaled X A R N F := by
  constructor
  · intro p
    have sm : ContDiffAt ℝ ∞ (F p) (zoom (X p) (R p) 0) := by simpa using hs p
    exact contDiffAt_const.smul (sm.comp _ (zoom_smooth _ _).contDiffAt)
  intro α hα
  exact (h α hα).congr fun p => (zoom_word (hs p) _ _ α).symm

theorem Scaled.diff (h : Scaled X A R (N+1) F)
    (hs : ∀ p, ContDiffAt ℝ ∞ (F p) (X p)) (i : Index) :
    Scaled X (fun p => A p * R p) R N (fun p => step i (F p)) :=
  (Ordinary.SmoothJetBound.diff h i).germ fun p => (zoom_step (hs p) _ _ i).symm

def Slopes (X : S → Point) (R : S → ℝ) (N : ℕ) (g : S → Chart) :=
  ∀ i : Index, SmoothJetBound (fun _ : S => (0:Point)) N
    (fun p y => (g p).graphSlope (Cartesian.e i) (zoom (X p) (R p) y))

theorem Scaled.pull (h : Scaled X A R (N+1) F)
    (hs : ∀ p, ContDiffAt ℝ ∞ (F p) (X p)) (slope : Slopes X R N g) (i : Index) :
    Scaled X (fun p => A p * R p) R N (fun p => (g p).pullStep i (F p)) := by
  have prod := (slope i).smul (h.diff hs (some 0))
  apply (Ordinary.SmoothJetBound.add (h.diff hs i) prod).germ
  intro p
  filter_upwards [] with y
  simp only [Chart.pullStep,smul_add]
  rw [smul_comm (A p * R p) ((g p).graphSlope _ _)]
  rfl

theorem scaled_pullWord (h : Scaled X A R N F)
    (hs : ∀ p, ContDiffAt ℝ ∞ (F p) (X p)) (slope : Slopes X R N g)
    (reg : ∀ p i, ContDiffAt ℝ ∞ ((g p).graphSlope (Cartesian.e i)) (X p))
    (α : Word) (hα : α.length ≤ N) :
    Bound (fun p => (A p * R p ^ α.length) • (g p).pullWord α (F p) (X p)) := by
  induction α generalizing N A F with
  | nil =>
    refine (h.2 [] (Nat.zero_le _)).congr ?_
    intro p
    change A p • F p (zoom (X p) (R p) 0) = (A p * R p ^ 0) • F p (X p)
    rw [zoom_zero,pow_zero,mul_one]
  | cons i α ih =>
    cases N with
    | zero => simp at hα
    | succ n =>
      have sub : Slopes X R n g := fun j => (slope j).reduce
      have sm (p : S) : ContDiffAt ℝ ∞ ((g p).pullStep i (F p)) (X p) :=
        (step_smooth (hs p) i).add ((reg p i).smul (step_smooth (hs p) (some 0)))
      refine (ih (h.pull hs sub i) sm sub (by simp at hα; omega)).congr ?_
      intro p
      simp only [List.length_cons,pow_succ',mul_assoc,Chart.pullWord]

theorem scaled_composition {z : S → Point}
    (h : Scaled (fun p => (g p).graph (z p)) A R N F)
    (hs : ∀ p, ContDiffAt ℝ ∞ (F p) ((g p).graph (z p)))
    (slope : Slopes (fun p => (g p).graph (z p)) R N g)
    (reg : ∀ p, Smooth (g p) (z p)) (α : Word) (hα : α.length ≤ N) :
    Bound (fun p => (A p * R p ^ α.length) • jet α (F p ∘ (g p).graph) (z p)) := by
  refine (scaled_pullWord h hs slope
    (fun p i => Chart.graphSlope_smooth (reg p).valid (reg p).physical _) α hα).congr ?_
  intro p
  rw [Chart.pullWord_eq (reg p).valid_germ (reg p).physical (hs p)]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.scaled_composition

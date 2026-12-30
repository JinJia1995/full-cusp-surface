import MHDFourCusp.TiltedRestart27Conclusions

/-!
# Derivatives at fixed physical time on the incoming domain

Pull a within-derivative back by the time translation. Uniqueness on
the flat strip determines its value even at the top. In particular,
the angular derivative is taken with physical time held fixed.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (since place inset_eq past closedStrip unique_closed
  since_smooth place_smooth angle_in)
open PressureWord.Top.Joint.Fiber.Lifted (row)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

variable {T : Angles → ℝ} {r δ : ℝ}

/-- Identify the derivative in every direction by composing with
the forward translation on a set with unique derivatives. -/
theorem physical_axis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (st : ContDiff ℝ 10 T) (sf : ContDiffOn ℝ 10 f (closedStrip (-r) r δ))
    {x : X} (hx : x ∈ past T (-r) r δ) (p : X) :
    fderivWithin ℝ (f ∘ since T) (past T (-r) r δ) x p =
      fderivWithin ℝ f (closedStrip (-r) r δ) (since T x) (unshift T x.2.1 p) := by
  let S := closedStrip (-r) r δ
  let W := past T (-r) r δ
  let y := since T x
  have hy : y ∈ S := hx
  have e (z : X) : since T (place T z) = z := by simp [place,inset_eq,since]
  have ex : place T y = x := by simp [y,place,inset_eq,since]
  have sub : MapsTo (place T) S W := fun z hz => show since T (place T z) ∈ S by rwa [e]
  have sm : ContDiffOn ℝ 10 (f ∘ since T) W :=
    sf.comp (since_smooth st).contDiffOn (fun _ h => h)
  have h := (sm.differentiableOn (by decide) x hx).hasFDerivWithinAt
  have h' : HasFDerivWithinAt (f ∘ since T)
      (fderivWithin ℝ (f ∘ since T) W x) W (place T y) := by rw [ex]; exact h
  have d := h'.comp y (((place_smooth st).differentiable (by decide) y).hasFDerivAt.hasFDerivWithinAt) sub
  have eq : (f ∘ since T) ∘ place T = f := by funext z; simp only [Function.comp_apply,e]
  rw [eq] at d
  have val := DFunLike.congr_fun (d.fderivWithin (unique_closed _ _ _ _ hy)) (unshift T x.2.1 p)
  rw [ContinuousLinearMap.comp_apply,place_derivative (st.differentiable (by decide)),
    show y.2.1 = x.2.1 from rfl,shift_cancel] at val
  exact val.symm

/-- Repeated ordinary coordinate derivatives, one-sided on the last face. -/
def partialOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set X) (p : X) (f : X → E) (x : X) : E := fderivWithin ℝ f W x p

theorem partialOn_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set X} {f g : X → E} (h : EqOn f g W) (p : X) :
    EqOn (partialOn W p f) (partialOn W p g) W := by
  intro x hx
  exact DFunLike.congr_fun (fderivWithin_congr' h hx) p

variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family} {b : Budget}
  {k M ε : ℝ} {Y L : Angles → ℝ} {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}

/-- The packed differential in the limit is the derivative of the actual
pulled back field. The last three entries compute derivatives of the
longitude itself, through order three in the pressure label. -/
theorem ClosedPressureChart.physical (h : ClosedPressureChart u i b k M ε T Y L Φ F G)
    (st : ContDiff ℝ 10 T) :
    let W := past T (-(ε^8)) (ε^8) (ε^50/16)
    let s := since T
    let f := Φ ∘ s
    let q := fun x => (F (s x)).1
    let J := partialOn W ea f
    let J₁ := partialOn W ea J
    ContDiffOn ℝ 10 f W ∧ ContDiffOn ℝ 10 (F ∘ s) W ∧ ContDiffOn ℝ 10 (G ∘ s) W ∧
    (∀ x ∈ W,
      fderivWithin ℝ f W x = row ((fixedEigen i).scaled ε) (F (s x)) ∧
      fderivWithin ℝ (F ∘ s) W x = G (s x) ∧
      (∀ p, fderivWithin ℝ q W x p = (G (s x) p).1) ∧
      (∀ j, partialOn W (angle_in (Pi.single j 1)) f x = (F (s x)).2.1.2 j) ∧
      J x = (F (s x)).2.1.1 ∧ J₁ x = (G (s x) ea).2.1.1 ∧
      partialOn W et J x = (G (s x) et).2.1.1) ∧
    ∀ z a, a ∈ Ioo (-(ε^8)) (ε^8) → 0 < ε →
      partialOn W ea J₁ (T z,z,a) = fderiv ℝ (slopeJ G) (z,a) (0,1) := by
  intro W s f q J J₁
  obtain ⟨⟨sx,sf,sg,_,_,axis,_,_⟩,_,d,dd⟩ := h
  let S := closedStrip (-(ε^8)) (ε^8) (ε^50/16)
  have sub : MapsTo s W S := fun _ h => h
  have ss := (since_smooth st).contDiffOn (s := W)
  have sf' : ContDiffOn ℝ 10 (F ∘ s) W := sf.comp ss sub
  have row' (x) (hx : x ∈ W) :
      fderivWithin ℝ f W x = row ((fixedEigen i).scaled ε) (F (s x)) := by
    apply ContinuousLinearMap.ext
    intro p
    exact (physical_axis st sx hx p).trans (((axis _ (sub hx)).2 _).1.trans
      (congrArg _ (shift_cancel T x.2.1 p)))
  have field (x) (hx : x ∈ W) : fderivWithin ℝ (F ∘ s) W x = G (s x) := by
    apply ContinuousLinearMap.ext
    intro p
    exact (physical_axis st sf hx p).trans (((axis _ (sub hx)).2 _).2.trans
      (congrArg _ (shift_cancel T x.2.1 p)))
  have label : EqOn J ((fun y => (F y).2.1.1) ∘ s) W := by
    intro x hx
    exact (DFunLike.congr_fun (row' x hx) ea).trans (row_normal _ _)
  have ea' (x : X) : unshift T x.2.1 ea = ea := by simp [unshift,ea]
  have et' (x : X) : unshift T x.2.1 et = et := by simp [unshift,et]
  have next : EqOn J₁ ((fun y => (G y ea).2.1.1) ∘ s) W := by
    intro x hx
    refine (partialOn_congr label ea hx).trans ((physical_axis st sf.snd.fst.fst hx ea).trans ?_)
    rw [ea']
    exact (d _ (sub hx)).2.2.1
  refine ⟨sx.comp ss sub,sf',sg.comp ss sub,?_,?_⟩
  · intro x hx
    refine ⟨row' x hx,field x hx,?_,?_,label hx,next hx,?_⟩
    · intro p
      refine (physical_axis st sf.fst hx p).trans ?_
      have proj := (sf.differentiableOn (by decide) _ (sub hx)).hasFDerivWithinAt.fst
      rw [proj.fderivWithin (unique_closed _ _ _ _ (sub hx))]
      exact congrArg Prod.fst (((physical_axis st sf hx p).symm).trans
        (DFunLike.congr_fun (field x hx) p))
    · intro j
      exact (DFunLike.congr_fun (row' x hx) _).trans (row_side _ _ j)
    · refine (partialOn_congr label et hx).trans ((physical_axis st sf.snd.fst.fst hx et).trans ?_)
      rw [et']
      exact (d _ (sub hx)).2.2.2.1
  intro z a ha he
  have top : since T (T z,z,a) = (0,z,a) := by simp [since]
  have hy : ((T z,z,a) : X) ∈ W := by
    change since T (T z,z,a) ∈ S
    rw [top]
    exact ⟨⟨neg_lt_zero.mpr (by positivity),le_rfl⟩,ha⟩
  have smooth : ContDiffOn ℝ 10 (fun y => (G y ea).2.1.1) S :=
    (sg.clm_apply contDiffOn_const).snd.fst.fst
  refine (partialOn_congr next ea hy).trans ((physical_axis st smooth hy ea).trans ?_)
  rw [top,ea']
  exact dd z a ha

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.physical_axis
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.ClosedPressureChart.physical

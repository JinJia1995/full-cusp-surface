import MHDFourCusp.TiltedRestart27Conclusions
import MHDFourCusp.TiltedRestart27Modulus

/-!
# The pressure inverse throughout the terminal interval

One estimate gives strict monotonicity, continuous inversion
and a cubic inverse modulus on all incoming slices, including the
terminal one. The inverse formula uses physical pressure and its
left trace at a cusp.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (slab open_sub_closed)
open PressureWord.Top.Joint.Fiber.Lifted (row)
open PressureWord.Top.Joint (clockFactor fastFactor clockFactor_pos)
open PressureWord.Sobolev (poleMatrix)
open FullAtlas (event)
open CubeTrace (signedRealCubeRoot)
open PressureWord.Top.Joint.Fiber.Roof (unique_closed)
open Tube (Labels Slice)

theorem cubic_inverse {r c C h a : ℝ} {J Φ A : ℝ → ℝ}
    (g : Slice J r c C h a) (dx : ∀ l ∈ Labels r, HasDerivAt Φ (J l) l)
    (read : ∀ l ∈ Labels r, A (Φ l) = l) :
    let I := Icc (Φ (-r)) (Φ r)
    StrictMonoOn Φ (Labels r) ∧ ContinuousOn Φ (Labels r) ∧
    BijOn Φ (Labels r) I ∧ ContinuousOn A I ∧
    (∀ x ∈ I, A x ∈ Labels r ∧ Φ (A x) = x) ∧
    ∀ x ∈ I, ∀ y ∈ I, c/12 * |A x-A y|^3 ≤ |x-y| := by
  intro I
  have hp : ContinuousOn Φ (Labels r) := fun x hx => (dx x hx).continuousAt.continuousWithinAt
  have mono : MonotoneOn Φ (Labels r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hp
      (fun l hl => (dx l (interior_subset hl)).differentiableAt.differentiableWithinAt) ?_
    intro l hl
    have x := interior_subset hl
    rw [(dx l x).deriv]
    exact (mul_nonneg g.lo.le (add_nonneg g.time (sq_nonneg _))).trans (g.bounds _ x).1
  have strict : StrictMonoOn Φ (Labels r) := by
    intro x hx y hy hxy
    apply lt_of_le_of_ne (mono hx hy hxy.le)
    intro eq
    exact hxy.ne ((read x hx).symm.trans ((congrArg A eq).trans (read y hy)))
  have span : -r ≤ r := by linarith only [g.radius]
  have onto : SurjOn Φ (Labels r) I := intermediate_value_Icc span hp
  have inv (x) (hx : x ∈ I) : A x ∈ Labels r ∧ Φ (A x) = x := by
    obtain ⟨l,hl,rfl⟩ := onto hx
    rw [read _ hl]
    exact ⟨hl,rfl⟩
  have control (x) (hx : x ∈ I) (y) (hy : y ∈ I) : c/12 * |A x-A y|^3 ≤ |x-y| := by
    have low := g.inverse_distance dx (inv _ hx).1 (inv _ hy).1
    rwa [(inv _ hx).2,(inv _ hy).2] at low
  refine ⟨strict,hp,⟨?_,strict.injOn,onto⟩,?_,inv,control⟩
  · intro x hx
    exact ⟨mono (left_mem_Icc.mpr span) hx hx.1,mono hx (right_mem_Icc.mpr span) hx.2⟩
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  have pos : 0 < c/12 := div_pos g.lo (by norm_num)
  refine ⟨c/12*ε^3,mul_pos pos (pow_pos he 3),?_⟩
  intro y hy dist
  rw [Real.dist_eq] at dist ⊢
  exact (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
    (lt_of_mul_lt_mul_left ((control y hy x hx).trans_lt dist) pos.le)

theorem closed_label_deriv {r δ : ℝ} {Φ : X → ℝ} {F : X → Q} {s : ℝ} {z : Angles}
    (sx : ContDiffOn ℝ 10 Φ (closedStrip (-r) r δ))
    (read : ∀ y ∈ closedStrip (-r) r δ, fderivWithin ℝ Φ (closedStrip (-r) r δ) y ea = (F y).2.1.1)
    (hs : s ∈ Ioc (-δ) 0) {l : ℝ} (hl : l ∈ Ioo (-r) r) :
    HasDerivAt (fun b => Φ (s,z,b)) (F (s,z,l)).2.1.1 l := by
  let line := fun b => ((s,z,b) : X)
  have maps : MapsTo line (Ioo (-r) r) (closedStrip (-r) r δ) :=
    fun b hb => ⟨hs,hb⟩
  have path : HasDerivAt line ea l :=
    (hasDerivAt_const l s).prodMk ((hasDerivAt_const l z).prodMk (hasDerivAt_id' l))
  have left := (sx.differentiableOn (by decide) _ (maps hl)).hasFDerivWithinAt
  have der := left.comp_hasDerivWithinAt l path.hasDerivWithinAt maps
  rw [read _ (maps hl)] at der
  exact der.hasDerivAt (isOpen_Ioo.mem_nhds hl)

variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family} {b : Budget}
  {k M ε A H K l H' V t₀ : ℝ} {T Y : Angles → ℝ}

/-- Reading pressure on the terminal slice always means the left
physical trace. No value of the solution on a cusp is evaluated. -/
def incomingValue (u : Development P₀) (T : Angles → ℝ) (z : Angles) (t x : ℝ) : State :=
  if t < T z then u.sol (event t x z) else physicalTrace u (T z) z x

def PressureCoordinates (u : Development P₀) (i : Family) (k ε : ℝ) (T Y L : Angles → ℝ)
    (Φ : X → ℝ) (F : X → Q) (C : ℝ) : Prop :=
    let r := ε^8/2
    let δ := ε^50/16
    let s := PressureWord.Top.Joint.Fiber.Roof.since T
    let W := PressureWord.Top.Joint.Fiber.Roof.past T (-(ε^8)) (ε^8) δ
    (∀ z, L z ∈ Ioo (-r) r ∧ Φ (0,z,L z) = Y z) ∧
    ContDiffOn ℝ 10 (Φ ∘ s) W ∧ ContDiffOn ℝ 10 (fun y => (F (s y)).1) W ∧
    ∀ z, ∀ t ∈ Ioc (T z-δ) (T z),
      let f := fun x => Φ (t-T z,z,x)
      let R := Icc (f (-r)) (f r)
      let state := incomingValue u T z t
      let pressure := fun x => ((fixedEigen i).scaled ε).ℓ (state x)-C
      StrictMonoOn f (Labels r) ∧ ContinuousOn f (Labels r) ∧
      BijOn f (Labels r) R ∧ ContinuousOn pressure R ∧
      (∀ x ∈ R, pressure x ∈ Labels r ∧ f (pressure x) = x) ∧
      (∀ x ∈ R, ∀ y ∈ R, tubeLow i k/12 * |pressure x-pressure y|^3 ≤ |x-y|) ∧
      (t < T z → ∀ a ∈ Labels r, 0 < (F (t-T z,z,a)).2.1.1) ∧
      ∀ a ∈ Labels r, pressure (f a) = a ∧ state (f a) = (F (t-T z,z,a)).1 ∧
        state (f a) MHD.p = (ε*Pressure.slope i)*(a+C)

theorem IncomingAt.coordinates {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}
    {L : Angles → ℝ} (result : IncomingAt u i b k M ε A H K l H' V t₀ T Y Φ F G L)
    (he : 0 < ε) (st : ContDiff ℝ 10 T) :
    ∃ C : ℝ, PressureCoordinates u i k ε T Y L Φ F C := by
  obtain ⟨chart,contacts⟩ := result
  obtain ⟨⟨sx,sf,_,_,_,_,live,edge⟩,⟨⟨C,offset⟩,_⟩,der,_⟩ := chart
  refine ⟨C,?_⟩
  unfold PressureCoordinates
  intro r δ s W
  have hs := PressureWord.Top.Joint.Fiber.Roof.since_smooth st
  have sub : MapsTo s W (closedStrip (-(ε^8)) (ε^8) δ) := fun _ h => h
  refine ⟨fun z => ⟨(contacts z).2.1,(contacts z).2.2.1⟩,sx.comp hs.contDiffOn sub,
    (sf.comp hs.contDiffOn sub).fst,?_⟩
  intro z t ht f R state pressure
  have hr : 0 < ε^8 := pow_pos he 8
  have hδ : 0 < δ := div_pos (pow_pos he 50) (by norm_num)
  have height : t-T z ∈ Ioc (-δ) 0 :=
    ⟨by linarith only [ht.1],sub_nonpos.mpr ht.2⟩
  have label (v) (hv : v ∈ Labels r) : v ∈ Ioo (-(ε^8)) (ε^8) := half_radius hr hv
  have given (v) (hv : v ∈ Labels r) : pressure (f v) = v ∧
      state (f v) = (F (t-T z,z,v)).1 ∧ state (f v) MHD.p = (ε*Pressure.slope i)*(v+C) := by
    have value : incomingValue u T z t (f v) = (F (t-T z,z,v)).1 := by
      rcases lt_or_eq_of_le ht.2 with lt|eq
      · rw [incomingValue,if_pos lt]
        have physical := (live (t-T z,z,v) ⟨⟨height.1,sub_neg.mpr lt⟩,label v hv⟩).2.2.1
        change (F (t-T z,z,v)).1 = u.sol (event (T z+(t-T z)) (f v) z) at physical
        rw [add_comm (T z),sub_add_cancel] at physical
        exact physical.symm
      · unfold f
        rw [incomingValue,eq,if_neg (lt_irrefl _),sub_self]
        exact (edge z v (label v hv)).2.limUnder_eq
    have fee := offset (t-T z,z,v) ⟨height,label v hv⟩
    refine ⟨?_,value,?_⟩
    · change ((fixedEigen i).scaled ε).ℓ (incomingValue u T z t (f v))-C = v
      rw [value,fee.1,add_sub_cancel_right]
    · change incomingValue u T z t (f v) MHD.p = _
      rw [value]
      exact fee.2
  obtain ⟨_,_,_,_,_,_,_,_,_,m,xc,_,_,tube⟩ := contacts z
  have dx (v) (hv : v ∈ Labels r) :=
    closed_label_deriv (z := z) (F := F) sx (fun y hy => (der y hy).1) height (label v hv)
  let J := fun v => (F (t-T z,z,v)).2.1.1
  have g : Slice J r (tubeLow i k) (tubeHigh i b) (ε*(T z-t)) (L z) := by
    rcases lt_or_eq_of_le ht.2 with lt|eq
    · exact (tube.2.1 t ⟨ht.1,lt⟩).2.1
    have old := (tube.2.1 (T z-δ/2) ⟨sub_lt_sub_left (half_lt_self hδ) _,sub_lt_self _ (half_pos hδ)⟩).2.1
    rw [eq,sub_self,mul_zero]
    refine ⟨old.radius,old.lo,old.hi,le_rfl,old.inside,?_,?_⟩
    · have cont : Continuous (fun v : ℝ => ((t-T z,z,v) : X)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      exact (sf.continuousOn.comp cont.continuousOn
        (fun v hv => show ((t-T z,z,v) : X) ∈ closedStrip (-(ε^8)) (ε^8) δ from
          ⟨height,label v hv⟩)).snd.fst.fst
    intro v hv
    have bounds := tube.2.2.2.1 v hv
    rw [zero_add]
    unfold J
    rw [eq]
    exact ⟨bounds.1,bounds.2.1⟩
  obtain ⟨strict,cont,bij,reg,inv,control⟩ :=
    cubic_inverse (A := pressure) (Φ := f) g dx (fun v hv => (given v hv).1)
  refine ⟨strict,cont,bij,reg,inv,control,?_,given⟩
  intro lt v hv
  exact (tube.2.2.2.2.1 t ⟨ht.1,lt⟩ v hv).2.1

theorem Incoming.coordinates (result : Incoming u i b k M ε A H K l H' V t₀ T Y)
    (he : 0 < ε) (st : ContDiff ℝ 10 T) :
    ∃ (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q) (L : Angles → ℝ) (C : ℝ),
    ClosedPressureChart u i b k M ε T Y L Φ F G ∧
    let r := ε^8/2
    let δ := ε^50/16
    let s := PressureWord.Top.Joint.Fiber.Roof.since T
    let W := PressureWord.Top.Joint.Fiber.Roof.past T (-(ε^8)) (ε^8) δ
    (∀ z, L z ∈ Ioo (-r) r ∧ Φ (0,z,L z) = Y z) ∧
    ContDiffOn ℝ 10 (Φ ∘ s) W ∧ ContDiffOn ℝ 10 (fun y => (F (s y)).1) W ∧
    ∀ z, ∀ t ∈ Ioc (T z-δ) (T z),
      let f := fun x => Φ (t-T z,z,x)
      let R := Icc (f (-r)) (f r)
      let state := incomingValue u T z t
      let pressure := fun x => ((fixedEigen i).scaled ε).ℓ (state x)-C
      StrictMonoOn f (Labels r) ∧ ContinuousOn f (Labels r) ∧
      BijOn f (Labels r) R ∧ ContinuousOn pressure R ∧
      (∀ x ∈ R, pressure x ∈ Labels r ∧ f (pressure x) = x) ∧
      (∀ x ∈ R, ∀ y ∈ R, tubeLow i k/12 * |pressure x-pressure y|^3 ≤ |x-y|) ∧
      (t < T z → ∀ a ∈ Labels r, 0 < (F (t-T z,z,a)).2.1.1) ∧
      ∀ a ∈ Labels r, pressure (f a) = a ∧ state (f a) = (F (t-T z,z,a)).1 ∧
        state (f a) MHD.p = (ε*Pressure.slope i)*(a+C) := by
  obtain ⟨Φ,F,G,L,h⟩ := result
  obtain ⟨C,hC⟩ := h.coordinates he st
  exact ⟨Φ,F,G,L,C,h.1,hC⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.cubic_inverse
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.Incoming.coordinates
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.IncomingAt.coordinates

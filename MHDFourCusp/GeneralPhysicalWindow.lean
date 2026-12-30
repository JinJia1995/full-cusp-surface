import MHDFourCusp.GeneralPhysicalLabelLine

/-!
# Pressure coordinate and derivative on the incoming time interval
-/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open FullAtlas (event)
open PressureRows (Eigen Args db)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (past since angle_in)
open PressureWord.Top.Joint.Fiber.Wave.Signed (derivative amplitude physicalColumn numerator covector residue)
open CartesianEnergy.FiniteLimit
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {i : Family} {n : ℕ} {b : PencilBounds} {c : IncomingBounds} {e : Eigen}
    {C : Set (PencilBounds × IncomingBounds)} {A B β ε t₀ : ℝ} {T Y L : Angles → ℝ}
    {Φ : X → ℝ} {F : X → PressureWord.Q} {G : X → X →L[ℝ] PressureWord.Q} {z : Angles}

/-- On each physical time slice the chart is invertible even at contact.
At the last time the value of the state denotes its incoming trace. -/
def PressureWindow (v : Development (Cauchy.problem S g)) (i : Family)
    (β ε : ℝ) (T L : Angles → ℝ) (f : X → ℝ) (q : X → State) (D : ℝ) : Prop :=
  let r := ε^8/2
  let δ := ε^50/16
  let W := past T (-(ε^8)) (ε^8) δ
  let J := partialOn W ea f
  ∀ z, ∀ t ∈ Ioc (T z-δ) (T z),
    let x := fun a => f (t,z,a)
    let I := Icc (x (-r)) (x r)
    let U := incomingValue v T z t
    let label := fun y => U y p / (ε*gauge i β) - D
    StrictMonoOn x (Tube.Labels r) ∧ BijOn x (Tube.Labels r) I ∧
    ContinuousOn x (Tube.Labels r) ∧ ContinuousOn label I ∧
    (∀ y ∈ I, label y ∈ Tube.Labels r ∧ x (label y) = y) ∧
    ∀ a ∈ Tube.Labels r, let u := (t,z,a)
      let y := event t (x a) z
      u ∈ W ∧ q u = U (x a) ∧ q u p = (ε*gauge i β)*(a+D) ∧ label (x a) = a ∧
      0 ≤ J u ∧ (J u = 0 ↔ t = T z ∧ a = L z) ∧
      (t < T z → 0 < J u ∧ y ∈ v.dom ∧
        partialOn W ea q u = J u • fderiv ℝ v.sol y db ∧
        J u * (fderiv ℝ v.sol y db) p = ε*gauge i β)

theorem pressure_window {D : ℝ}
    (main : BranchIncomingAt e (background β) (gauge i β) v i b.w b.k b.M ε
      c.trace c.ray c.modulus c.lower c.upper c.drift t₀ T Y Φ F G L)
    (coords : BranchCoordinates e (gauge i β) v i b.k ε T Y L Φ F D)
    (contact : BranchContact e (gauge i β) v i b.w b.k ε c.lower c.upper c.drift
      t₀ T Y L (Φ ∘ since T) (fun y => (F (since T y)).1))
    (he : 0 < ε) (row : e.ℓ = Pressure.row (gauge i β)) :
    PressureWindow v i β ε T L (Φ ∘ since T) (fun y => (F (since T y)).1) D := by
  unfold PressureWindow
  intro r δ W J z t ht x I U label
  obtain ⟨_,sf,sq,_,_,spacing,_⟩ := contact
  obtain ⟨mono,cont,bij,cont',right,_,_,left⟩ := coords.2.2.2 z t ht
  have lab : label = fun y => (e.scaled ε).ℓ (U y)-D := by
    funext y
    change U y p / (ε*gauge i β) - D = ε⁻¹ * e.ℓ (U y) - D
    rw [row]
    change _ = ε⁻¹ * ((gauge i β)⁻¹ * U y p) - D
    rw [div_eq_mul_inv,mul_inv]
    ring
  refine ⟨mono,bij,cont,lab.symm ▸ cont',?_,?_⟩
  · rw [lab]
    exact right
  intro a ha u y
  obtain ⟨here,good,zero,pos⟩ := spacing z t ht a ha
  obtain ⟨ll,state,pressure⟩ := left a ha
  have val : (F (since T u)).1 = U (x a) := state.symm
  refine ⟨here,val,?_,?_,good,zero,?_⟩
  · exact (congrArg (fun w : State => w p) val).trans pressure
  · rw [lab]
    exact ll
  intro lt
  obtain ⟨D',signed⟩ := main.1.2.1.1
  have openLabel : a ∈ Ioo (-(ε^8)) (ε^8) := by
    have h := half_lt_self (pow_pos he 8)
    exact ⟨(neg_lt_neg h).trans_le ha.1,ha.2.trans_lt h⟩
  refine ⟨pos lt,pressure_ray (v := v) (D := D') sf sq ⟨ht.1,lt⟩ openLabel ?_⟩
  intro w hw point
  let u' := ((t-T z,z,w) : X)
  have times : t-T z ∈ Ioo (-δ) 0 := ⟨by linarith only [ht.1],sub_neg.mpr lt⟩
  have image : cartesianImage T Φ u' = point := by
    change event (T z+(t-T z)) (x w) z = point
    rw [add_comm (T z),sub_add_cancel]
  obtain ⟨_,mem,field,sm⟩ := main.1.1.2.2.2.2.2.2.1 u' ⟨times,hw⟩
  rw [image] at mem field sm
  exact ⟨mem,sm,field,(signed u' ⟨Ioo_subset_Ioc_self times,hw⟩).2⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.pressure_window


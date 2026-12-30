import MHDFourCusp.GeneralPhysicalContactLaw
import MHDFourCusp.GeneralPhysicalProfileTransfer

/-!
# One chart for the cubic trace, the derivative residue and the similarity limit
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

/-- All contact parameters are actual one-sided derivatives at the same point.
The input x has coordinates (physical time, transverse angles, pressure label). -/
def ContactJet (v : Development (Cauchy.problem S g)) (i : Family) (e : Eigen)
    (A β ε t₀ : ℝ) (T Y L : Angles → ℝ) (f : X → ℝ) (q : X → State) : Prop :=
  let W := past T (-(ε^8)) (ε^8) (ε^50/16)
  let J := partialOn W ea f
  let Ja := partialOn W ea J
  ∀ z, let x := (T z,z,L z)
       let d := -partialOn W et J x
       let B := partialOn W ea Ja x/6
       let R := partialOn W ea q x
       let K := fun j => partialOn W (angle_in (Pi.single j 1)) f x
       x ∈ W ∧ L z ∈ Ioo (-(ε^8/2)) (ε^8/2) ∧ |L z| ≤ ε^25 ∧
       f x = Y z ∧ J x = 0 ∧ Ja x = 0 ∧ 0 < d ∧ 0 < B ∧
       (997/1000:ℝ)*i.k*ε ≤ d ∧ d ≤ (1003/1000:ℝ)*i.k*ε ∧
       partialOn W et f x = Wave.homogeneous e (q x) (Wave.normal K) ∧
       ∃ m xc : ℝ → ℝ,
         ContactLaw v i e A β ε t₀ T Y z xc (q x,K) R d B ∧
         CubicProfile v ε (T z) (L z) d B z f J R m xc ∧
         Tendsto (fun t => v.sol (event t (xc t) z)) (𝓝[<] (T z)) (𝓝 (q x))

theorem contact_jet
    (main : BranchIncomingAt e (background β) (gauge i β) v i b.w b.k b.M ε
      c.trace c.ray c.modulus c.lower c.upper c.drift t₀ T Y Φ F G L)
    (hb : β ∈ fields) (he : 0 < ε) (uniform : UniformBounds C A)
    (hc : (b,c) ∈ C) (row : e.ℓ = Pressure.row (gauge i β)) (st : ContDiff ℝ 10 T) :
    ContactJet v i e A β ε t₀ T Y L (Φ ∘ since T) (fun x => (F (since T x)).1) := by
  unfold ContactJet
  intro W J Ja z x d B R K
  obtain ⟨_,_,_,read,last⟩ := main.1.physical st
  obtain ⟨small,inner,place,station,lo,hi,pos,beta,tr,m,xc,grad,law,tube⟩ := main.2 z
  have sub {w : ℝ} (hw : w ∈ Tube.Labels (ε^8/2)) : w ∈ Ioo (-(ε^8)) (ε^8) := by
    have h := half_lt_self (pow_pos he 8)
    exact ⟨(neg_lt_neg h).trans_le hw.1,hw.2.trans_lt h⟩
  have openLabel := sub (Ioo_subset_Icc_self inner)
  have top : since T x = (0,z,L z) := by simp [since,x]
  have here : x ∈ W := by
    change since T x ∈ Roof.closedStrip (-(ε^8)) (ε^8) (ε^50/16)
    rw [top]
    exact ⟨⟨neg_lt_zero.mpr (by positivity),le_rfl⟩,openLabel⟩
  obtain ⟨axis,_,state,side,j,ja,time⟩ := read x here
  rw [top] at axis state side j ja time
  have slope : K = (F (0,z,L z)).2.1.2 := funext side
  have col : R = (G (0,z,L z) ea).1 := state ea
  have rate : d = -(G (0,z,L z) et).2.1.1 := congrArg Neg.neg time
  have cubic : B = fderiv ℝ (slopeJ G) (z,L z) (0,1)/6 :=
    congrArg (fun a : ℝ => a/6) (last z (L z) openLabel he)
  have hit : (Φ ∘ since T) x = Y z := by rw [Function.comp_apply,top]; exact place
  refine ⟨here,inner,small,hit,j.trans law.1,ja.trans station,?_,?_,?_,?_,?_,m,xc,?_,?_,?_⟩
  · rwa [rate]
  · rwa [cubic]
  · rw [rate]
    exact lo
  · rw [rate]
    exact hi
  · simp only [slope,top]
    exact (DFunLike.congr_fun axis et).trans (contact_speed e ε law.1)
  · simp only [slope,top,col,rate,cubic]
    exact contact_law hb he uniform hc row pos beta tr grad law
  · rw [col,rate,cubic]
    apply (cubic_profile tube).of_eq he inner
    intro t ht w hw
    have h : (t,z,w) ∈ W :=
      ⟨⟨by change -(ε^50/16) < t-T z; linarith only [ht.1],sub_nonpos.mpr ht.2.le⟩,sub hw⟩
    exact (read _ h).2.2.2.2.1.symm
  · simp only [top]
    exact tube.2.2.2.2.2.2.1

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.contact_jet


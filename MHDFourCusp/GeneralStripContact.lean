import MHDFourCusp.FormationContact
import MHDFourCusp.GeneralStripPhysicalAxes
import MHDFourCusp.GeneralStripPole

/-!
# Simple cusp and derivative identities on the actual one-sided domain
-/
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (past since angle_in)
open PressureWord.Top.Joint (clockFactor fastFactor)

open scoped ContDiff

variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family} {b : Budget}
  {k M ε A H K l H' V t₀ : ℝ} {T Y L : Angles → ℝ}
  {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}
variable {e₀ : PressureRows.Eigen} {U₀ : State} {d₀ : ℝ}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

def BranchContact (e₀ : PressureRows.Eigen) (d₀ : ℝ) (u : Development P₀) (i : Family) (b : Budget) (k ε l H' V t₀ : ℝ)
    (T Y L : Angles → ℝ) (f : X → ℝ) (q : X → State) : Prop :=
  let r := ε^8/2
  let δ := ε^50/16
  let W := past T (-(ε^8)) (ε^8) δ
  let J := partialOn W ea f
  let J₁ := partialOn W ea J
  ContDiff ℝ 10 L ∧ ContDiffOn ℝ 10 f W ∧ ContDiffOn ℝ 10 q W ∧
  (∀ j : Fin 2, Function.Periodic L (Pi.single j (2*Real.pi))) ∧
  (∀ x ∈ W, ∀ j : Fin 2, let v := (x.1,x.2.1+Pi.single j (2*Real.pi),x.2.2)
      v ∈ W ∧ f v = f x ∧ q v = q x) ∧
  (∀ z, ∀ t ∈ Ioc (T z-δ) (T z), ∀ a ∈ Tube.Labels r,
    (t,z,a) ∈ W ∧ 0 ≤ J (t,z,a) ∧ (J (t,z,a) = 0 ↔ t = T z ∧ a = L z) ∧
    (t < T z → 0 < J (t,z,a))) ∧
  ∀ z, let y := (T z,z,L z)
       let R := partialOn W ea q y
       let d := -partialOn W et J y
       let normalSlope := fun j => partialOn W (angle_in (Pi.single j 1)) f y
       L z ∈ Ioo (-r) r ∧ |L z| ≤ ε^25 ∧
       f y = Y z ∧ J y = 0 ∧ J₁ y = 0 ∧
       partialOn W et J y < 0 ∧ 0 < partialOn W ea J₁ y ∧
       clockFactor i*ε ≤ d ∧ d ≤ fastFactor i*ε ∧
       ∃ xc : ℝ → ℝ, BranchGradient e₀ u i b k ε l H' V t₀ (T z) (Y z) z xc ∧
         BranchPole e₀ d₀ u i ε T Y z xc (q y,normalSlope) R d

private theorem branch_label_inner (he : 0 < ε) {a : ℝ} (ha : a ∈ Tube.Labels (ε^8/2)) :
    a ∈ Ioo (-(ε^8)) (ε^8) := by
  have pos := pow_pos he 8
  exact ⟨(neg_lt_neg (half_lt_self pos)).trans_le ha.1,ha.2.trans_lt (half_lt_self pos)⟩

private theorem branch_label_time (he : 0 < ε) {z : Angles} {a t : ℝ}
    (ht : t ∈ Ioc (T z-ε^50/16) (T z)) (ha : a ∈ Tube.Labels (ε^8/2)) :
    ((t,z,a) : X) ∈ past T (-(ε^8)) (ε^8) (ε^50/16) := by
  have low : -(ε^50/16) < t-T z := by linarith only [ht.1]
  exact ⟨⟨low,sub_nonpos.mpr ht.2⟩,branch_label_inner he ha⟩

theorem BranchIncomingAt.contact (h : BranchIncomingAt e₀ U₀ d₀ u i b k M ε A H K l H' V t₀ T Y Φ F G L)
    (he : 0 < ε) (hd₀ : d₀ ≠ 0) (row₀ : e₀.ℓ = Pressure.row d₀)
    (hk : 0 < k) (st : ContDiff ℝ 10 T)
    (per : ∀ j : Fin 2, Function.Periodic T (Pi.single j (2*Real.pi))) :
    BranchContact e₀ d₀ u i b k ε l H' V t₀ T Y L (Φ ∘ since T) (fun x => (F (since T x)).1) := by
  unfold BranchContact
  intro r δ W J J₁
  obtain ⟨smooth,field,_,read,last⟩ := h.1.physical st
  obtain ⟨_,periods,repeat'⟩ := h.1.2.1
  have hd : 0 < δ := div_pos (pow_pos he 50) (by norm_num)
  refine ⟨h.1.1.2.2.2.1,smooth,field.fst,periods,?_,?_,?_⟩
  · intro x hx j v
    let Δ : Angles := Pi.single j (2*Real.pi)
    have sy : since T v = ((since T x).1,x.2.1+Δ,x.2.2) := by
      change (x.1-T (x.2.1+Δ),x.2.1+Δ,x.2.2) = (x.1-T x.2.1,x.2.1+Δ,x.2.2)
      rw [show T (x.2.1+Δ) = T x.2.1 from per j _]
    obtain ⟨eq,fq,_⟩ := repeat' _ hx j
    refine ⟨?_,?_,?_⟩
    · change since T v ∈ Roof.closedStrip (-(ε^8)) (ε^8) δ
      rw [sy]
      exact ⟨hx.1,hx.2⟩
    · rw [Function.comp_apply,sy]
      exact eq
    · change (F (since T v)).1 = (F (since T x)).1
      rw [sy]
      exact congrArg Prod.fst fq
  · intro z t ht a ha
    have here := branch_label_time he ht ha
    obtain ⟨_,_,_,_,_,_,_,_,_,m,xc,_,_,tube⟩ := h.2 z
    refine ⟨here,?_⟩
    have j : J (t,z,a) = (F (t-T z,z,a)).2.1.1 := (read _ here).2.2.2.2.1
    rw [j]
    rcases ht.2.eq_or_lt with hz | lt
    · subst t
      obtain ⟨lo,_,crit⟩ := tube.2.2.2.1 a ha
      exact ⟨(mul_nonneg (tubeLow_pos i hk).le (sq_nonneg _)).trans lo,
        crit.trans (and_iff_right rfl).symm,fun lt => (lt_irrefl _ lt).elim⟩
    have pos := (tube.2.2.2.2.1 t ⟨ht.1,lt⟩ a ha).2.1
    exact ⟨pos.le,iff_of_false pos.ne' (fun eq => lt.ne eq.1),fun _ => pos⟩
  intro z y R d normalSlope
  obtain ⟨small,inner,point,station,lo,hi,pos,beta,_,m,xc,grad,coeff,_⟩ := h.2 z
  have ha : L z ∈ Tube.Labels r := Ioo_subset_Icc_self inner
  have here : y ∈ W := branch_label_time he (right_mem_Ioc.mpr (sub_lt_self _ hd)) ha
  have top : since T y = (0,z,L z) := by simp [since,y]
  obtain ⟨_,_,state,side,j,j₁,time⟩ := read _ here
  rw [top] at state side j j₁ time
  have terminal : J y = 0 := j.trans coeff.1
  have jt : partialOn W et J y = (G (0,z,L z) et).2.1.1 := time
  have jaa : partialOn W ea J₁ y = fderiv ℝ (slopeJ G) (z,L z) (0,1) :=
    last z _ (branch_label_inner he ha) he
  have p₀ : (Φ ∘ since T) y = Y z := by rw [Function.comp_apply,top]; exact point
  have rate : d = -(G (0,z,L z) et).2.1.1 := congrArg Neg.neg jt
  refine ⟨inner,small,p₀,terminal,j₁.trans station,?_,?_,rate.symm ▸ lo,rate.symm ▸ hi,
    xc,grad,?_⟩
  · rw [jt]
    exact neg_pos.mp pos
  · rw [jaa]
    linarith only [beta]
  have slope : normalSlope = (F (0,z,L z)).2.1.2 := funext side
  have column : R = (G (0,z,L z) ea).1 := state ea
  change BranchPole e₀ d₀ u i ε T Y z xc ((F (since T y)).1,normalSlope) R d
  rw [slope,column,rate,top]
  exact coeff.pole he hd₀ row₀

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.BranchIncomingAt.contact

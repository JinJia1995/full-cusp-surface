import MHDFourCusp.FormationRows

/-!
# One derivative gained by the physical longitude

The angular velocity of the selected label drops out of the
differential of the terminal position. The identity holds for all
angular directions, including points at which the time is stationary.
-/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof
open scoped ContDiff

variable {n : ℕ} {r δ : ℝ} {L Y : Angles → ℝ} {Φ : X → ℝ}

theorem position_gain (hn : 1 ≤ n) (hd : 0 < δ)
    (sl : ContDiff ℝ n L) (inside : ∀ z, L z ∈ Ioo (-r) r)
    (sp : ContDiffOn ℝ (n+1 : ℕ) Φ (closedStrip (-r) r δ))
    (top : ∀ z, Φ (0,z,L z) = Y z)
    (zero : ∀ z, fderivWithin ℝ Φ (closedStrip (-r) r δ) (0,z,L z) ea = 0) :
    ContDiff ℝ (n+1 : ℕ) Y ∧
    ∀ z, fderiv ℝ Y z = (fderivWithin ℝ Φ (closedStrip (-r) r δ) (0,z,L z)).comp angle_in := by
  let path := fun z : Angles => ((0,z,L z) : X)
  let W := closedStrip (-r) r δ
  have entry : MapsTo path univ W := fun z _ => ⟨⟨neg_lt_zero.mpr hd,le_rfl⟩,inside z⟩
  have regular : ContDiff ℝ n path := contDiff_const.prodMk (contDiff_id.prodMk sl)
  have deriv (z) : HasFDerivAt Y ((fderivWithin ℝ Φ W (path z)).comp angle_in) z := by
    let d := (0 : Angles →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Angles).prod (fderiv ℝ L z))
    have dp : HasFDerivAt path d z := (hasFDerivAt_const (x := z) (c := (0:ℝ))).prodMk
      ((hasFDerivAt_id _).prodMk ((sl.differentiable (by exact_mod_cast hn) z).hasFDerivAt))
    have ds := (sp.differentiableOn (by simp) _ (entry (mem_univ z))).hasFDerivWithinAt
    have main := hasFDerivWithinAt_univ.mp (ds.comp z dp.hasFDerivWithinAt entry)
    have eq : (fderivWithin ℝ Φ W (path z)).comp d =
        (fderivWithin ℝ Φ W (path z)).comp angle_in := by
      apply ContinuousLinearMap.ext
      intro p
      have split : d p = angle_in p + (fderiv ℝ L z p) • ea := by
        change ((0,p,fderiv ℝ L z p) : X) = ((0,p,0) : X) + _ • ea
        simp [ea]
      have dz : fderivWithin ℝ Φ W (path z) ea = 0 := zero z
      rw [ContinuousLinearMap.comp_apply,split,map_add,map_smul,dz,smul_zero,add_zero]
      rfl
    rw [show Y = Φ ∘ path from (funext top).symm,← eq]
    exact main
  have dy : fderiv ℝ Y = fun z => (fderivWithin ℝ Φ W (path z)).comp angle_in :=
    funext fun z => (deriv z).fderiv
  refine ⟨?_,fun z => congrFun dy z⟩
  rw [Nat.cast_succ,contDiff_succ_iff_fderiv,dy]
  have fee : ContDiffOn ℝ n (fderivWithin ℝ Φ W) W :=
    sp.fderivWithin (unique_closed _ _ _) (by simp)
  have dc : ContDiff ℝ n (fderivWithin ℝ Φ W ∘ path) :=
    contDiffOn_univ.mp (fee.comp regular.contDiffOn entry)
  exact ⟨fun z => (deriv z).differentiableAt,by simp,dc.clm_comp contDiff_const⟩

variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family} {b : Budget}
    {k M ε A H K l H' V t₀ : ℝ} {T : Angles → ℝ}
    {F : X → Q} {G : X → X →L[ℝ] Q}

def Improved (n : ℕ) (ε : ℝ) (T Y L : Angles → ℝ) (Φ : X → ℝ) (F : X → Q) : Prop :=
  let W := closedStrip (-(ε^8)) (ε^8) (ε^50/16)
  let P := past T (-(ε^8)) (ε^8) (ε^50/16)
  ContDiff ℝ n L ∧ ContDiff ℝ (n+1 : ℕ) T ∧ ContDiff ℝ (n+1 : ℕ) Y ∧
  ContDiffOn ℝ (n+1 : ℕ) F W ∧ ContDiffOn ℝ (n+1 : ℕ) Φ W ∧
  ContDiffOn ℝ (n+1 : ℕ) (F ∘ since T) P ∧ ContDiffOn ℝ (n+1 : ℕ) (Φ ∘ since T) P

theorem IncomingAt.improve (h : IncomingAt u i b k M ε A H K l H' V t₀ T Y Φ F G L)
    (he : 0 < ε) (hk : 0 < k) (rowOK : RegularRow i M ε)
    (hn : 1 ≤ n) (st : ContDiff ℝ n T)
    (cost : ContDiffOn ℝ n G (closedStrip (-(ε^8)) (ε^8) (ε^50/16))) :
    Improved n ε T Y L Φ F := by
  obtain ⟨sl,st'⟩ := h.gain he hk hn st cost
  obtain ⟨sf,sp,back⟩ := h.1.recover rowOK st' cost
  have hd : 0 < ε^50/16 := by positivity
  have label (z) := (h.clock_law he hk (st.differentiable (by exact_mod_cast hn)) z).1
  have zero (z) : fderivWithin ℝ Φ (closedStrip (-(ε^8)) (ε^8) (ε^50/16)) (0,z,L z) ea = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,coef,_⟩ := h.2 z
    exact (h.1.2.2.1 (0,z,L z) ⟨⟨neg_lt_zero.mpr hd,le_rfl⟩,label z⟩).1.trans coef.1
  have sy := (position_gain (Y := Y) hn hd sl label sp (fun z => (h.2 z).2.2.1) zero).1
  exact ⟨sl,st',sy,sf,sp,back⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.position_gain
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.IncomingAt.improve

import MHDFourCusp.CollarRoofGlue
import MHDFourCusp.CollarExteriorLocal
import Mathlib.Algebra.Field.Periodic

/-! Extend a physical band known on one transverse period to the
whole Cartesian slice. No longitudinal periodicity is used. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.CollarRoof
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary Set Filter
open MHD.PressureWord
open Terminal.EntranceCell
open scoped ContDiff Topology

private def pairY (a b : ℝ) : Y 2 := Fin.cases a (fun _ => b)

private theorem pair_step₀ (a b h : ℝ) :
    pairY (a+h) b = pairY a b+h • (Pi.single 0 1 : Y 2) := by
  ext j
  fin_cases j <;> simp [pairY,Pi.single_apply] <;> rfl

private theorem pair_step₁ (a b h : ℝ) :
    pairY a (b+h) = pairY a b+h • (Pi.single 1 1 : Y 2) := by
  ext j
  fin_cases j <;> simp [pairY,Pi.single_apply] <;> rfl

private theorem event_step (t x : ℝ) (y : Y 2) (j : Fin 2) (h : ℝ) :
    event t x (y+h • (Pi.single j 1 : Y 2)) = event t x y+h • e (some j.succ) := by
  unfold event
  rw [liftY_step]
  abel

theorem all_transverse_of_periodic {π : ℝ} (hπ : 0 < π)
    {F : Space 2 → Prop}
    (hPer : ∀ j : Fin 2, Function.Periodic F (π • e (some j.succ)))
    {t x : ℝ} (h : ∀ y : Y 2, (∀ j, y j ∈ Icc 0 π) → F (event t x y)) :
    ∀ y : Y 2, F (event t x y) := by
  intro y
  have hp₀ : Function.Periodic (fun a => F (event t x (pairY a (y 1)))) π := by
    intro a
    simp only [pair_step₀,event_step]
    exact hPer 0 (event t x (pairY a (y 1)))
  obtain ⟨a,ha,hea⟩ := hp₀.exists_mem_Ico₀ hπ (y 0)
  have hp₁ : Function.Periodic (fun b => F (event t x (pairY a b))) π := by
    intro b
    simp only [pair_step₁,event_step]
    exact hPer 1 (event t x (pairY a b))
  obtain ⟨b,hb,heb⟩ := hp₁.exists_mem_Ico₀ hπ (y 1)
  have hy : pairY (y 0) (y 1) = y := by
    ext j
    fin_cases j <;> rfl
  change F (event t x (pairY (y 0) (y 1))) = F (event t x (pairY a (y 1))) at hea
  change F (event t x (pairY a (y 1))) = F (event t x (pairY a b)) at heb
  rw [← hy,hea,heb]
  apply h
  intro j
  fin_cases j
  · exact Ico_subset_Icc_self ha
  · exact Ico_subset_Icc_self hb

theorem Development.band_periodic {P : FullBoundary.Problem 2 MHD.State}
    (u : Development P) {K : Set MHD.State} {π : ℝ} (hπ : 0 < π)
    (hPeriod : ∀ j : Fin 2, P.period j = π) {t x : ℝ}
    (h : ∀ y : Y 2, (∀ j, y j ∈ Icc 0 π) →
      event t x y ∈ u.dom ∧ u.sol (event t x y) ∈ K) :
    ∀ y : Y 2, event t x y ∈ u.dom ∧ u.sol (event t x y) ∈ K := by
  refine all_transverse_of_periodic (F := fun p => p ∈ u.dom ∧ u.sol p ∈ K) hπ ?_ h
  intro j p
  apply propext
  rw [← hPeriod j]
  constructor
  · intro hp
    have hdom := (u.periodic j p).mp hp.1
    exact ⟨hdom, (u.shift j p hdom) ▸ hp.2⟩
  · intro hp
    exact ⟨(u.periodic j p).mpr hp.1, (u.shift j p hp.1).symm ▸ hp.2⟩

/-- Periodicity of smoothness and normalized jets uses agreement of
germs inside the development, not a globally periodic extension of
its field outside the physical domain. -/
theorem Development.smooth_data_periodic {P : FullBoundary.Problem 2 MHD.State}
    (u : Development P) {K : Set MHD.State} (ε A : ℝ) (m : ℕ) (j : Fin 2) :
    Function.Periodic
      (fun p : Space 2 => 0 < time 2 p ∧ p ∈ u.dom ∧ u.sol p ∈ K ∧
        ContDiffAt ℝ ∞ u.sol p ∧
        ∀ α : Word, α.length ≤ m → ‖jet α (scaledField ε u.sol) p‖ ≤ A)
      (P.period j • e (some j.succ)) := by
  intro p
  let d := P.period j • e (some j.succ)
  have ht : time 2 (p+d) = time 2 p := time_shift p _ j
  have hm : p+d ∈ u.dom ↔ p ∈ u.dom := u.periodic j p
  have transport (hp : p ∈ u.dom) (ht₀ : 0 < time 2 p) :
      u.sol (p+d) = u.sol p ∧
      (ContDiffAt ℝ ∞ u.sol (p+d) ↔ ContDiffAt ℝ ∞ u.sol p) ∧
      (∀ α : Word, jet α (scaledField ε u.sol) (p+d) = jet α (scaledField ε u.sol) p) := by
    have hin : ∀ᶠ x in 𝓝 p, x ∈ u.dom := u.nhds_of_pos hp ht₀
    have he : (fun x => u.sol (x+d)) =ᶠ[𝓝 p] u.sol :=
      hin.mono fun x hx => u.shift j x hx
    refine ⟨he.self_of_nhds,?_,?_⟩
    · constructor
      · intro h
        have hs : ContDiffAt ℝ ∞ (fun x => u.sol (x+d)) p :=
          h.comp p (contDiffAt_id.add contDiffAt_const)
        exact hs.congr_of_eventuallyEq he.symm
      · intro h
        have hs : ContDiffAt ℝ ∞ (fun x => u.sol (x+d)) p :=
          h.congr_of_eventuallyEq he
        have hs' : ContDiffAt ℝ ∞ (fun x => u.sol (x+d)) (p+d-d) := by
          simpa only [add_sub_cancel_right] using hs
        have hShift : ContDiffAt ℝ ∞ (fun x : Space 2 => x-d) (p+d) :=
          contDiffAt_id.sub contDiffAt_const
        have hfinal := hs'.comp (p+d) hShift
        simpa only [Function.comp_def,sub_add_cancel] using hfinal
    · intro α
      have hj : (fun x => scaledField ε u.sol (x+d)) =ᶠ[𝓝 p] scaledField ε u.sol :=
        he.mono fun x h => by simp only [scaledField,h]
      have hz := congrFun (StripNorm.mixed_translate e α (scaledField ε u.sol) d) p
      exact hz.symm.trans ((jet_congr hj α).self_of_nhds)
  apply propext
  constructor
  · rintro ⟨ht₀,hp,hK,hsm,hj⟩
    have tt := ht ▸ ht₀
    obtain ⟨he,hs,hf⟩ := transport (hm.mp hp) tt
    exact ⟨tt,hm.mp hp,he ▸ hK,hs.mp hsm,fun α hn => (hf α) ▸ hj α hn⟩
  · rintro ⟨ht₀,hp,hK,hsm,hj⟩
    obtain ⟨he,hs,hf⟩ := transport hp ht₀
    exact ⟨ht.symm ▸ ht₀,hm.mpr hp,he.symm ▸ hK,hs.mpr hsm,fun α hn => (hf α).symm ▸ hj α hn⟩

end MHDFourCusp.CollarRoof
end
#print axioms MHDFourCusp.CollarRoof.all_transverse_of_periodic
#print axioms MHDFourCusp.CollarRoof.Development.smooth_data_periodic

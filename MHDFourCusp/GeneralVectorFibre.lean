import MHDFourCusp.GeneralVectorChart

/-!
# Smooth pressure fibres for a family of genuine restarted states
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.Centered
open Cusp FullShear FullBoundary Set Filter Topology
open Divergence (Point)
open scoped ContDiff
variable {U : State} {W : Set State} {ρ : ℝ} {datum : Cauchy.Datum}
    {u : Development (Cauchy.problem W datum)}
open PressureRows (Chart CartesianJet Eigen pressureX pressureY jetAt forward)
open PressureWord (step)

theorem Room.fibre (room : Room U W ρ) {I : Type} (hu : Greatest u)
    (E d : ℝ) (hE : 0 ≤ E) (hd : 0 < d)
    (R T : I → Space → ℝ) (g : I → Datum)
    (hDat : ∀ i, Trace U u ρ E d (R i) (T i) (g i))
    (e : Eigen) (κ γ δ L M C : ℝ) (hSpec : Branch U e κ) (hκ : 0 < κ)
    (hγ : 0 < γ) (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ τ > 0, ∀ (i : I) (a s k : ℝ) (y : FullAtlas.Y 2) (l r A B c : ℝ),
        0 < k → k ≤ C →
        OldRestartBracket u.sol (R i) (T i) e.ℓ a s k (normalPoint 0 y) l r A B d δ γ →
        Icc l r ⊆ Ioo L M →
        (∀ x ∈ Icc l r,
          let p₀ := event (a+s*k) (normalPoint x y)
          γ ≤ pressureX e.ℓ (jetAt u.sol p₀) ∧
          dist (u.sol p₀) U ≤ κ ∧
          ‖pressureY e.ℓ (jetAt u.sol p₀)‖ ≤ κ*pressureX e.ℓ (jetAt u.sol p₀)) →
        ∀ h ∈ Ioc 0 τ, ∀ v ∈ Icc A B,
          let t := a+(s+h)*k
          let p := fun x => event t (normalPoint x y)
          PressureFibre u.dom u.sol e c l r v p (event t (normalPoint (v-c) y)) := by
  obtain ⟨τ₀,hτ₀,hGood⟩ := room.pressure hu E d hE hd R T g hDat e κ γ δ L M hκ hγ hδ
  let τ := τ₀/(C+1)
  have hC1 : 0 < C+1 := by linarith only [hC]
  have hτ : 0 < τ := div_pos hτ₀ hC1
  refine ⟨τ,hτ,?_⟩
  intro i a s k y l r A B c hk hkC hb hRange hEntry h hh v hv t p
  have hd' : h*k ∈ Ioc 0 τ₀ := by
    refine ⟨mul_pos hh.1 hk,?_⟩
    have h := (le_div_iff₀ hC1).mp hh.2
    have h' := mul_le_mul_of_nonneg_left hkC hh.1.le
    nlinarith only [h,h',hh.1]
  let P := fun x => e.ℓ (u.sol (p x))
  have hAll (x : ℝ) (hx : x ∈ Icc l r) :
      (p x ∈ u.dom ∧ 0 < clock (p x) ∧ Cartesian.longitudinal 2 (p x) ∈ Ioo L M ∧
         0 < pressureX e.ℓ (jetAt u.sol (p x)) ∧
         dist (PressureRows.input e.ℓ (jetAt u.sol (p x))) (U,0) < 2*κ) ∧
      ContDiffAt ℝ ∞ u.sol (p x) ∧ γ/2 ≤ pressureX e.ℓ (jetAt u.sol (p x)) ∧
      |P x - pressureOnLine u.sol e.ℓ (a+s*k) (normalPoint 0 y) x| ≤ δ/2 := by
    obtain ⟨hR,hT⟩ := hb.flat x hx
    rw [normalPoint_pressureLine] at hR hT
    have ⟨hX,hU,hY⟩ := hEntry x hx
    have hData := hGood i (normalPoint x y) (h*k) hT hd' (hRange hx)
    dsimp only at hData
    have htime : h*k+R i (normalPoint x y) = t := by rw [hR]; dsimp [t]; ring
    rw [htime,hR] at hData
    simpa only [P,p,pressureOnLine,normalPoint_pressureLine] using hData hX hU hY
  have hDf (x : ℝ) (hx : x ∈ Icc l r) :
      HasDerivAt P (pressureX e.ℓ (jetAt u.sol (p x))) x := by
    have hl : HasDerivAt p PressureRows.db x := by
      have hh : p = fun x => event t (normalPoint 0 y)+x • PressureRows.db :=
        funext (fun x => section_event_normal_shift t x y)
      rw [hh]
      simpa only [one_smul,zero_add] using
        ((hasDerivAt_const x (event t (normalPoint 0 y))).add
          ((hasDerivAt_id' x).smul_const PressureRows.db))
    exact e.ℓ.hasFDerivAt.comp_hasDerivAt x
      (((hAll x hx).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hl)
  have hPL : P l < v := by
    have h := (abs_le.mp (hAll l (left_mem_Icc.mpr hb.width.le)).2.2.2).2
    linarith only [h,hb.leftRoom,hv.1,hδ]
  have hPR : v < P r := by
    have h := (abs_le.mp (hAll r (right_mem_Icc.mpr hb.width.le)).2.2.2).1
    linarith only [h,hb.rightRoom,hv.2,hδ]
  have hcont : ContinuousOn P (Icc l r) := fun x hx =>
    (hDf x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn P (Icc l r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc l r) hcont ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hDf x (Ioo_subset_Icc_self hx)).deriv]
    exact (hAll x (Ioo_subset_Icc_self hx)).1.2.2.2.1
  obtain ⟨x,hx,hval⟩ := intermediate_value_Icc hb.width.le hcont ⟨hPL.le,hPR.le⟩
  have hx' : x ∈ Ioo l r := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
    · intro h; rw [h, hval] at hPL; exact (lt_irrefl _) hPL
    · intro h; rw [← h,hval] at hPR; exact (lt_irrefl _) hPR
  refine ⟨fun w hw => ⟨(hAll w hw).1.1,(hAll w hw).1.2.1,(hAll w hw).2.1⟩,hPL,hPR,
    ⟨x,⟨hx',hval⟩,fun w hw => hmono.injOn (Ioo_subset_Icc_self hw.1) hx (hw.2.trans hval.symm)⟩,?_⟩
  intro w hw hroot
  obtain ⟨⟨hd,ht,_,hpos,hroom⟩,hs,_,_⟩ := hAll w (Ioo_subset_Icc_self hw)
  obtain ⟨φ,hPatch,hs',hcenter⟩ := room.patch (c := c) hSpec (p w) hd ht hs hpos hroom
  have hfwd : forward u.sol e.ℓ c (p w) = event t (normalPoint (v-c) y) := by
    unfold forward
    rw [hroot,show PressureRows.label (p w) = w by
      change PressureRows.label (event t (normalPoint w y)) = w
      rw [event_normalPoint]; exact FullAtlas.long_event _ _ _]
    change event t (normalPoint w y)+(v-c-w) • PressureRows.db = _
    rw [section_event_normal_shift t w y,section_event_normal_shift t (v-c) y,
      add_assoc,← add_smul]
    congr 2
    ring
  exact ⟨φ,hPatch,hfwd ▸ hs',hfwd ▸ hcenter⟩

end MHDFourCusp.MHD.GraphVector.Centered
end
#print axioms MHDFourCusp.MHD.GraphVector.Centered.Room.fibre

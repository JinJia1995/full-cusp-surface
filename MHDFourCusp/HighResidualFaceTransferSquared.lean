import MHDFourCusp.HighNearJets
import MHDFourCusp.HighPlaneResidualSquared

/-! Transport just the residual projection. The constant is fixed by
the incoming family, then preserved on every matching trial prefix.
The input is the residual estimate on the original entrance face. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Set MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureRows (Chart)

theorem Near.residual_jet₂_of_le {b : Box} {g : PressureRows.Chart} {ε C : ℝ} {n : ℕ}
    (hn : n ≤ 13)
    (h : Near b g ε) (he : 0 ≤ ε) (hu : ε ≤ 1)
    (hface : ∀ z ∈ Icc b.lo b.hi, ∀ α : Word, α.length ≤ n →
      ‖(jet α (state g) (event b.start z)).2.2‖ ≤ C*ε^2) :
    b.On (fun x => ∀ α : Word, α.length ≤ n →
      ‖(jet α (state g) x).2.2‖ ≤ (C+2)*ε^2) := by
  intro s hs z hz α hα
  let v := jet α (state g) (event s z)
  let w := jet α (state g) (event b.start z)
  have hd := h s hs ⟨z,hz⟩ α (hα.trans hn)
  change ‖v-w‖ ≤ 2*ε^5 at hd
  have hp : ‖v.2.2-w.2.2‖ ≤ 2*ε^5 :=
    ((norm_snd_le (v-w).2).trans (norm_snd_le (v-w))).trans hd
  have ht := (norm_sub_norm_le v.2.2 w.2.2).trans hp
  have hx := hface z hz α hα
  change ‖w.2.2‖ ≤ C*ε^2 at hx
  change ‖v.2.2‖ ≤ (C+2)*ε^2
  have hε := pow_le_pow_of_le_one he hu (by decide : 2 ≤ 5)
  linarith only [ht,hx,hε]


theorem MatchesFace.residual_near₂ {B b : Box} {f g : PressureRows.Chart} {ε C : ℝ}
    {n : ℕ} (hm : MatchesFace B f b g) (h : Near b g ε)
    (he : 0 ≤ ε) (hu : ε ≤ 1) (hn : n ≤ 13)
    (hB : B.On (fun x => ∀ α : Word, α.length ≤ n →
        ‖(jet α (state f) x).2.2‖ ≤ C*ε^2)) :
    b.On (fun x => ∀ α : Word, α.length ≤ n →
      ‖(jet α (state g) x).2.2‖ ≤ (C+2)*ε^2) := by
  apply Near.residual_jet₂_of_le hn h he hu
  intro z hz α hα
  have hz' : z ∈ Icc B.lo B.hi := hm.cell ▸ hz
  rw [hm.time,(jet_congr (hm.state_germ z hz') α).eq_of_nhds]
  exact hB B.start (left_mem_Icc.mpr B.time) z hz' α hα

end MHDFourCusp.Terminal.EntranceCell

#print axioms MHDFourCusp.Terminal.EntranceCell.MatchesFace.residual_near₂

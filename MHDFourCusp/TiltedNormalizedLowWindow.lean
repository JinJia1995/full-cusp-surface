import MHDFourCusp.TiltedHigherLowJet

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology MeasureTheory
open PressureRows (Chart)
open PressureEnergy (Box event)
open Recovery.Product
open scoped ContDiff

/-- The entire normalized low window is a consequence of the actual
uncut mass bound and the entrance values. The short-clock drift pays
orders zero through thirteen, and the cut estimate pays higher orders. -/
theorem cut_normalized_low_window_of_mass_and_entrance
    (b : Box) (hwidth : b.lo 0 < b.hi 0) (E H c₀ B₀ : ℝ)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hc₀ : 0 < c₀) (hB₀ : 0 ≤ B₀) :
    ∃ U₀ : ℝ, 1 ≤ U₀ ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ (q : Chart) (F : Point → Point) (c : ℝ) (N : ℕ),
    let m := cutMinimum b (q.J ∘ F)
    ε ≤ 1 → c₀*ε ≤ c → 16 ≤ N →
    m b.start ≤ H*ε^50 →
    Time.Clock m b.start b.stop c →
    (∀ t ∈ Icc b.start b.stop, ∀ y : Cell b, q.J (F (event t y)) ≤ 1) →
    (∀ t ∈ Icc b.start b.stop, ∃ W : Set Point, IsOpen W ∧
      (∀ y : Cell b, event t y ∈ W) ∧ ContDiffOn ℝ ∞ (state q ∘ F) W) →
    (∀ t ∈ Icc b.start b.stop,
      let d := fun y : Cell b => pulledScaledDensity q F ε N (m t) (event t y)
      Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ y : Cell b, d y ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E) →
    (∀ y : Cell b, ∀ β : Word, β.length ≤ 13 →
      ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) (event b.start y)‖ ≤ B₀) →
    ∀ t ∈ Icc b.start b.stop, ∀ y : Cell b, ∀ β : Word, 2*β.length ≤ N+1 →
      (m t) ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) (event t y)‖ ≤ U₀ := by
  obtain ⟨C,hC,hhigh⟩ := cut_normalized_higher_low_jet_from_energy b hwidth
  obtain ⟨D,hD,hdrift⟩ := lowWord_drift_from_tilted_energy b hwidth
  let U₀ := max 1 (max (B₀+1) (C*Real.sqrt E))
  refine ⟨U₀,le_max_left _ _,?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, H ^ (1/10 : ℝ) * ε^3 < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul (continuous_id.pow 3)).continuousAt.eventually_lt
        continuousAt_const (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hsmall,tilted_drift_entry_scale (E := E) (C := D) hE hD hH hc₀]
    with ε he hε hscale
  change 0 < ε at he
  intro q F c N m he₁ hc hN hm₀ hclock hj1 hU hMass hInit t ht y β hβN
  have hm := hclock.pos t ht
  have hstart : b.start ∈ Icc b.start b.stop := ⟨le_rfl,hclock.ordered⟩
  have hmstart := hclock.pos b.start hstart
  have hmon : m t ≤ m b.start := by
    apply Time.nonincrease ht.1 (hclock.cont.mono (Icc_subset_Icc_right ht.2))
    intro v hv
    obtain ⟨d,hd,hd'⟩ := hclock.falls v ⟨hv.1,lt_of_lt_of_le hv.2 ht.2⟩
    exact ⟨d,hd,hd'.trans (neg_nonpos.mpr hclock.rate.le)⟩
  have hm₁ := hmon.trans hclock.initial
  obtain ⟨W,ho,hy,hs⟩ := hU t ht
  obtain ⟨W₀,ho₀,hy₀,hs₀⟩ := hU b.start hstart
  by_cases hβ : 14 ≤ β.length
  · have hL : Continuous (fun y : Cell b => event t y) :=
      Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
    have hJ : Continuous (cutLevel b (q.J ∘ F) t) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (hs.contDiffAt (ho.mem_nhds (hy y))).snd.fst.fst.continuousAt.comp
        (f := fun y : Cell b => event t y) hL.continuousAt
    have hne : Nonempty (Cell b) := ⟨⟨b.lo,left_mem_Icc.mpr b.sides⟩⟩
    letI := hne
    have hmJ (v : Cell b) : m t ≤ q.J (F (event t v)) :=
      (isCompact_range hJ).isLeast_sInf (range_nonempty _ ) |>.2 ⟨v,rfl⟩
    have hAmp := higher_low_spacing_pays_units hm.le he.le hH hε.le (hmon.trans hm₀)
    exact (hhigh q F t (m t) ε E N W hm hm₁ he he₁ hAmp hmJ (hj1 t ht) ho hy hs
      (hMass t ht).1 (hMass t ht).2 y β hβ hβN).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · have hl : β.length ≤ 13 := by omega
    let f := state q ∘ F
    let x := event t y
    let x₀ := event b.start y
    let w := pulledStateJet q F β x
    let w₀ := pulledStateJet q F β x₀
    let L : Q →L[ℝ] Q := ε⁻¹ • inputUnits ε
    have hraw := hdrift q F ε E c N he he₁ hE hN hclock hj1 hU hMass t ht y β hl
    have hraw' : ‖w-w₀‖ ≤ ε^5 := by
      refine (hraw.trans ?_).trans (hscale (m b.start) c hmstart.le hm₀ hc)
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
        (div_nonneg (by positivity) (mul_pos hclock.rate he).le)
    have heq : LowerMatrix.normalized ε ∘ f = fun x => L (f x) :=
      funext fun x => normalized_inputUnits ε he.ne' (f x)
    have hx : ContDiffAt ℝ ∞ f x := hs.contDiffAt (ho.mem_nhds (hy y))
    have hx₀ : ContDiffAt ℝ ∞ f x₀ := hs₀.contDiffAt (ho₀.mem_nhds (hy₀ y))
    have hw : jet β (LowerMatrix.normalized ε ∘ f) x = L w := by
      rw [heq]
      exact jet_linear hx L β
    have hw₀ : jet β (LowerMatrix.normalized ε ∘ f) x₀ = L w₀ := by
      rw [heq]
      exact jet_linear hx₀ L β
    have hLn (v : Q) : ‖L v‖ ≤ ε⁻¹*‖v‖ := by
      change ‖ε⁻¹ • inputUnits ε v‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
      refine mul_le_mul_of_nonneg_left ((inputUnits_norm ε he.le he₁ v).trans ?_) (inv_nonneg.mpr he.le)
      simp only [SmallDensity.scaled,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos he]
      have h₀ : 0 ≤ max |v.2.1.1| ‖v.2.1.2‖ := (abs_nonneg _).trans (le_max_left _ _)
      exact max_le_max le_rfl (max_le_max (mul_le_of_le_one_left h₀ he₁) le_rfl)
    have hInitial : ‖L w₀‖ ≤ B₀ := hw₀ ▸ hInit y β hl
    have hDiff : ‖L w-L w₀‖ ≤ 1 := by
      rw [← map_sub]
      calc
        _ ≤ ε⁻¹*‖w-w₀‖ := hLn _
        _ ≤ ε⁻¹*ε^5 := mul_le_mul_of_nonneg_left hraw' (inv_nonneg.mpr he.le)
        _ = ε^4 := by field_simp [he.ne'] <;> ring
        _ ≤ _ := pow_le_one₀ he.le he₁
    have hNow : ‖L w‖ ≤ B₀+1 := by
      calc
        _ = ‖(L w-L w₀) + L w₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖L w-L w₀‖ + ‖L w₀‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    change (m t)^low β * ‖jet β (LowerMatrix.normalized ε ∘ f) x‖ ≤ U₀
    rw [hw]
    have hml := Real.rpow_le_one hm.le hm₁ (le_max_left 0 _ : 0 ≤ low β)
    exact ((mul_le_of_le_one_left (norm_nonneg _) hml).trans hNow).trans
      ((le_max_left _ _).trans (le_max_right _ _))

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.cut_normalized_low_window_of_mass_and_entrance

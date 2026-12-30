import MHDFourCusp.TiltedFixedCutHeight
import MHDFourCusp.TiltedNestedRoof

/-! Localize a whole succession of tilted cuts using one maximal
relative height. Both the derivative budget and the roof gap are
uniform over the cut parameter. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.Chain Set Filter
open scoped ContDiff Topology

private abbrev es (j : Fin 3) : Space := Pi.single j 1

private theorem mixed_const_mul (β : List (Fin 3)) (θ : ℝ) {R : Space → ℝ} (hs : ContDiff ℝ ∞ R) :
    mixed es β (fun x => θ*R x) = fun x => θ*mixed es β R x := by
  induction β generalizing R with
  | nil => rfl
  | cons j β ih =>
    rw [mixed_cons,mixed_cons]
    have he : Chain.directional es j (fun x => θ*R x) =
        fun x => θ*Chain.directional es j R x := by
      funext x
      unfold Chain.directional
      rw [((hs.differentiable (by simp) x).hasFDerivAt.const_mul θ).fderiv]
      rfl
    rw [he]
    exact ih ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

private theorem mixed_add_const_positive (β : List (Fin 3)) (a : ℝ) {R : Space → ℝ}
    (hs : ContDiff ℝ ∞ R) (hβ : 0 < β.length) :
    mixed es β (fun x => a+R x) = mixed es β R := by
  cases β with
  | nil => simp at hβ
  | cons j β =>
    rw [mixed_cons,mixed_cons]
    apply congrArg (mixed es β)
    funext x
    unfold Chain.directional
    rw [((hs.differentiable (by simp) x).hasFDerivAt.const_add a).fderiv]

private theorem axis_eq (x : Space) : TiltedCutoff.axis x = x 0 := by
  simp [TiltedCutoff.axis]

/-- The inner height is a fixed normal cutoff of a fraction of the
maximal relative height. A roof lift chosen on the maximal cut works
for every fraction, because it is flat on the support of the cut
gradient. -/
theorem uniform_nested_cut_family_all_orders (center c₀ r a₁ a₂ a₃ a₄ : ℝ)
    (hc₀ : 0 ≤ c₀) (hc : c₀ < 9/16) (hr : 0 < r)
    (h₁ : 0 < a₁) (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) :
    ∃ η > 0, ∃ d > 0, d < r ∧
    ∀ (a : ℝ) (h : Space → ℝ), 0 < a → ContDiff ℝ ∞ h → HeightPeriods h →
      (∀ x, 0 ≤ h x ∧ h x ≤ η) →
      (∀ x, |x 0-center| ≤ a₂ → TiltedCutoff.slopeSize h x ≤ c₀) →
      ∃ (R T : Icc (0:ℝ) 1 → Space → ℝ),
        LocalCutShape R T center a₄ d ∧
        (∀ θ x, a ≤ R θ x ∧ R θ x ≤ a+θ.val*h x) ∧
        (∀ θ x, |x 0-center| ≤ a₁ → R θ x = a+θ.val*h x) ∧
        (∀ θ x, |x 0-center| ≤ a₃ → T θ x-R θ x = d) ∧
        ∀ N : ℕ, ∃ H ≥ (0:ℝ), ∀ θ x (β : List (Fin 3)), 0 < β.length → β.length ≤ N →
          ‖mixed es β (R θ) x‖ ≤ H := by
  obtain ⟨η,hη,d,hd,hdr,refRoof⟩ :=
    TiltedCutoff.nested_roof_geometry center c₀ (9/16) r a₁ a₂ a₃ a₄ hc₀ hc hr h₁ h₁₂ h₂₃ h₃₄
  refine ⟨η,hη,d,hd,hdr,?_⟩
  intro a h ha hs hp hHeight hSlope
  obtain ⟨R₀,T₀,hR,hT,hGeom,hGap,hPlateau,hFlat,hRaise,hOff,hPer⟩ :=
    refRoof a h ha hs hHeight (fun x hx => hSlope x (by simpa only [axis_eq] using hx))
  have hrp : HeightPeriods R₀ := by
    intro j
    exact (hPer _ (by simp [axis_eq,Pi.single_apply,Fin.succ_ne_zero]) (hp j)).1
  have htp : HeightPeriods T₀ := by
    intro j
    exact (hPer _ (by simp [axis_eq,Pi.single_apply,Fin.succ_ne_zero]) (hp j)).2
  let I := Icc (0:ℝ) 1
  let R := fun θ : I => fun x => a+θ.val*(R₀ x-a)
  let T := fun θ : I => fun x => R θ x+(T₀ x-R₀ x)
  have hRs (θ : I) : ContDiff ℝ ∞ (R θ) :=
    contDiff_const.add (contDiff_const.mul (hR.sub contDiff_const))
  have hTs (θ : I) : ContDiff ℝ ∞ (T θ) := (hRs θ).add (hT.sub hR)
  have heR (θ : I) (x : Space) :
      a ≤ R θ x ∧ R θ x ≤ a+θ.val*h x := by
    have h := hGeom x
    refine ⟨le_add_of_nonneg_right (mul_nonneg θ.property.1 (sub_nonneg.mpr h.1)),?_⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith only [h.2.1]) θ.property.1) _
  have hgR (θ : I) (x : Space) (j : Fin 3) :
      grad (R θ) x j = θ.val*grad R₀ x j := by
    unfold grad R
    rw [(((hR.differentiable (by simp) x).hasFDerivAt.sub_const a).const_mul θ.val).const_add a |>.fderiv]
    rfl
  have hSlopeR (θ : I) (x : Space) : slopeSize (grad (R θ) x) ≤ 9/16 := by
    unfold slopeSize
    simp only [hgR,abs_mul,abs_of_nonneg θ.property.1,← Finset.mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) θ.property.2).trans
      (hGeom x).2.2.1
  have hDiff (θ : I) (x : Space) : T θ x-R θ x = T₀ x-R₀ x := by dsimp only [T]; ring
  have hFlat' (θ : I) (x : Space) (hx : a₂ < |x 0-center|) : R θ =ᶠ[𝓝 x] fun _ => a := by
    filter_upwards [hFlat x (by simpa only [axis_eq] using hx)] with z hz
    simp [R,hz]
  have hSlopeT (θ : I) (x : Space) : slopeSize (grad (T θ) x) ≤ 9/16 := by
    by_cases hx : |x 0-center| ≤ a₂
    · have hc' : Continuous (fun z : Space => |z 0-center|) :=
        ((continuous_apply (0 : Fin 3)).sub continuous_const).abs
      have he : T θ =ᶠ[𝓝 x] fun z => R θ z+d := by
        filter_upwards [(isOpen_lt hc' continuous_const).mem_nhds (hx.trans_lt h₂₃)] with y hy
        change R θ y+(T₀ y-R₀ y) = _
        rw [hRaise y (by simpa only [axis_eq] using hy.le)]
      have hg : grad (T θ) x = grad (R θ) x := by
        unfold grad
        rw [he.fderiv_eq,((hRs θ).differentiable (by simp) x).hasFDerivAt.add_const d |>.fderiv]
      rw [hg]
      exact hSlopeR θ x
    · have he : T θ =ᶠ[𝓝 x] T₀ := by
        filter_upwards [hFlat' θ x (lt_of_not_ge hx),hFlat x (by simpa only [axis_eq] using lt_of_not_ge hx)]
          with z hz hz₀
        change R θ z+(T₀ z-R₀ z) = T₀ z
        rw [hz,hz₀]
        ring
      unfold slopeSize grad
      rw [he.fderiv_eq]
      exact (hGeom x).2.2.2
  refine ⟨R,T,?_,heR,?_,?_,?_⟩
  · refine ⟨hRs,hTs,?_,?_,hSlopeR,hSlopeT,fun θ x => ha.trans_le (heR θ x).1,?_,?_,?_⟩
    · intro θ j x
      change a+θ.val*(R₀ (x+(2*Real.pi) • es j.succ)-a) = a+θ.val*(R₀ x-a)
      rw [hrp j]
    · intro θ j x
      change R θ (x+(2*Real.pi) • es j.succ)+(T₀ (x+(2*Real.pi) • es j.succ)-
        R₀ (x+(2*Real.pi) • es j.succ)) = _
      simp only [R,hrp j x,htp j x]
      rfl
    · intro θ x
      rw [hDiff]
      exact hGap x
    · exact fun θ => ⟨a,fun x hx => hFlat' θ x (lt_trans (h₂₃.trans h₃₄) hx)⟩
    · intro θ x hx
      apply le_of_not_gt
      intro hh
      have hzero := hOff x (by simpa only [axis_eq] using hh.le)
      have hdiff := hDiff θ x
      rw [hzero,sub_self] at hdiff
      exact (sub_pos.mpr hx).ne' hdiff
  · intro θ x hx
    simp only [R,hPlateau x (by simpa only [axis_eq] using hx),add_sub_cancel_left]
  · intro θ x hx
    rw [hDiff]
    exact hRaise x (by simpa only [axis_eq] using hx)
  · intro N
    obtain ⟨H,hH,hWord⟩ := flat_periodic_height_words R₀ center a₂ a N hR hrp
      (fun x hx => hFlat x (by simpa only [axis_eq] using hx))
    refine ⟨H,hH,?_⟩
    intro θ x β hβ hN
    have he : R θ = fun x => (a-θ.val*a)+θ.val*R₀ x := by
      funext x
      dsimp only [R]
      ring
    rw [he,mixed_add_const_positive β _ (contDiff_const.mul hR) hβ,
      mixed_const_mul β θ.val hR,Real.norm_eq_abs,abs_mul,abs_of_nonneg θ.property.1]
    exact ((mul_le_of_le_one_left (abs_nonneg _) θ.property.2)).trans
      (by simpa only [Real.norm_eq_abs] using hWord x β hβ hN)

theorem uniform_nested_cut_family (center c₀ r a₁ a₂ a₃ a₄ : ℝ)
    (hc₀ : 0 ≤ c₀) (hc : c₀ < 9/16) (hr : 0 < r)
    (h₁ : 0 < a₁) (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) :
    ∃ η > 0, ∃ d > 0, d < r ∧
    ∀ (a : ℝ) (h : Space → ℝ), 0 < a → ContDiff ℝ ∞ h → HeightPeriods h →
      (∀ x, 0 ≤ h x ∧ h x ≤ η) →
      (∀ x, |x 0-center| ≤ a₂ → TiltedCutoff.slopeSize h x ≤ c₀) →
      ∃ (R T : Icc (0:ℝ) 1 → Space → ℝ) (H : ℝ), 0 ≤ H ∧
        LocalCutShape R T center a₄ d ∧
        (∀ θ x, a ≤ R θ x ∧ R θ x ≤ a+θ.val*h x) ∧
        (∀ θ x, |x 0-center| ≤ a₁ → R θ x = a+θ.val*h x) ∧
        (∀ θ x, |x 0-center| ≤ a₃ → T θ x-R θ x = d) ∧
        ∀ θ x (β : List (Fin 3)), 0 < β.length → β.length ≤ 7 →
          ‖mixed es β (R θ) x‖ ≤ H := by
  obtain ⟨η,hη,d,hd,hdr,hh⟩ := uniform_nested_cut_family_all_orders center c₀ r
    a₁ a₂ a₃ a₄ hc₀ hc hr h₁ h₁₂ h₂₃ h₃₄
  refine ⟨η,hη,d,hd,hdr,?_⟩
  intro a h ha hs hp hHeight hSlope
  obtain ⟨R,T,hShape,hLo,hPlat,hGap,hWord⟩ := hh a h ha hs hp hHeight hSlope
  obtain ⟨H,hH,hN⟩ := hWord 7
  exact ⟨R,T,H,hH,hShape,hLo,hPlat,hGap,hN⟩

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_nested_cut_family

#print axioms MHDFourCusp.MHD.GraphVector.uniform_nested_cut_family_all_orders

import MHDFourCusp.TiltedVectorDatumWords
import MHDFourCusp.CollarCenteredCutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Cut off the physical trace only after proving bounds on the real
part of the augmented datum. The height's gradient has already
vanished where this wider cutoff changes. Thus the full augmented
perturbation is multiplied by one fixed scalar, without changing the
graph used by the restarted equation. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.Chain FullShear Set Filter
open scoped ContDiff Topology

private abbrev es (j : Fin 3) : Space := Pi.single j 1
private abbrev proj : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 0
private abbrev basePair : Aux := Aug.pair rest 0

def traceCut (χ : ℝ → ℝ) (u : Datum) (x : Space) : State :=
  rest + χ (x 0) • (u x-rest)

private theorem profile_cut_eq (χ : ℝ → ℝ) (R : Space → ℝ) (u : Datum) (x : Space)
    (hx : χ (x 0) = 1 ∨ grad R x = 0) :
    profile R (traceCut χ u) x - basePair =
      χ (x 0) • (profile R u x - basePair) := by
  apply Aug.state_ext
  · simp only [profile,traceCut,map_sub,map_smul,Aug.physical_pair,add_sub_cancel_left]
  · simp only [profile,map_sub,map_smul,Aug.passive_pair,sub_zero]
    rcases hx with h|h
    · rw [h,one_smul]
    · rw [h,map_zero,smul_zero]

private theorem bump_word_bound {c : ℝ} (χ : ContDiffBump c) :
    ∃ C ≥ (0:ℝ), ∀ α : List (Fin 3), α.length ≤ 6 → ∀ x : Space,
      ‖mixed es α ((⇑χ : ℝ → ℝ) ∘ proj) x‖ ≤ C := by
  classical
  have hs : ContDiff ℝ ∞ (⇑χ : ℝ → ℝ) := χ.contDiff
  have h (n : ℕ) : ∃ M ≥ (0:ℝ), ∀ z : ℝ, ‖iteratedFDeriv ℝ n (⇑χ) z‖ ≤ M := by
    have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hc := χ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) n
    obtain ⟨M,hM⟩ := (hs.continuous_iteratedFDeriv hn).bounded_above_of_compact_support hc
    exact ⟨max 0 M,le_max_left _ _,fun z => (hM z).trans (le_max_right _ _)⟩
  choose M hM hb using h
  refine ⟨∑ k ∈ Finset.range 7, M k,Finset.sum_nonneg (fun k _ => hM k),?_⟩
  intro α hα x
  rw [mixed_slots es α (hs.comp proj.contDiff),
    proj.iteratedFDeriv_comp_right (contDiff_infty.mp hs α.length) x le_rfl]
  change ‖iteratedFDeriv ℝ α.length (⇑χ) (proj x) (fun i => proj (es (slots α i)))‖ ≤ _
  have hd (j : Fin 3) : ‖proj (es j)‖ ≤ 1 := by
    by_cases hj : j = 0
    · subst j; simp [proj,es]
    · simp [proj,es,Pi.single_apply,hj,Ne.symm hj]
  have hprod : (∏ i : Fin α.length, ‖proj (es (slots α i))‖) ≤ 1 := by
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => norm_nonneg (proj (es (slots α i)))) (fun i _ => hd (slots α i))
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (((mul_le_of_le_one_right (norm_nonneg _) hprod).trans (hb _ _)).trans
      (Finset.single_le_sum (fun k _ => hM k) (Finset.mem_range.mpr (by omega))))

/-- Uniformly localize a family of real traces. Derivatives of the
augmented trace are required only in the covered closed slab. -/
theorem uniform_localized_trace_budget {I : Type} (c a b ρ A : ℝ)
    (ha : 0 < a) (hab : a < b) (hρ : 0 ≤ ρ) (hA : 0 ≤ A)
    (R : I → Space → ℝ) (u : I → Datum)
    (hR : ∀ i, ContDiff ℝ ∞ (R i))
    (hflat : ∀ i x, a < |x 0-c| → grad (R i) x = 0)
    (hslope : ∀ i x, slopeSize (grad (R i) x) ≤ 9/16)
    (hraw : ∀ i x, |x 0-c| ≤ b →
      ContDiffAt ℝ ∞ (fun y => profile (R i) (u i) y - basePair) x)
    (hword : ∀ i x, |x 0-c| ≤ b → ∀ α : List (Fin 3), α.length ≤ 6 →
      ‖mixed es α (fun y => profile (R i) (u i) y - basePair) x‖ ≤ A)
    (hval : ∀ i x, |x 0-c| ≤ b → u i x ∈ Metric.closedBall rest ρ)
    (hper : ∀ i (j : Fin 2) (x : Space), |x 0-c| ≤ b →
      u i (x+(2*Real.pi) • es j.succ) = u i x) :
    ∃ B ≥ (0:ℝ), ∃ g : I → Datum, ∀ i,
      ContDiff ℝ ∞ (g i) ∧ Periods (g i) ∧
      (∀ x, |x 0-c| ≤ a → g i x = u i x) ∧
      Bound (Metric.closedBall rest ρ) B (R i) (g i) := by
  let χ : ContDiffBump c := ⟨a,b,ha,hab⟩
  let ψ : Space → ℝ := (⇑χ : ℝ → ℝ) ∘ proj
  let g : I → Datum := fun i => traceCut χ (u i)
  let F : I → Space → Aux := fun i y => profile (R i) (u i) y - basePair
  have hψ : ContDiff ℝ ∞ ψ := χ.contDiff.comp proj.contDiff
  have hone (x : Space) (hx : |x 0-c| ≤ a) : χ (x 0) = 1 :=
    χ.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall,Real.dist_eq] using hx)
  have hzero (x : Space) (hx : b ≤ |x 0-c|) : χ (x 0) = 0 :=
    χ.zero_of_le_dist (by simpa only [Real.dist_eq] using hx)
  have hGerm (i : I) (x : Space) (hx : b < |x 0-c|) :
      (fun y => ψ y • F i y) =ᶠ[𝓝 x] fun _ => 0 := by
    have hc : Continuous (fun y : Space => |y 0-c|) := ((continuous_apply 0).sub continuous_const).abs
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hx] with y hy
    have hz : ψ y = 0 := hzero y hy.le
    rw [hz,zero_smul]
  have hEq (i : I) : (fun y => profile (R i) (g i) y - basePair) = fun y => ψ y • F i y := by
    funext x
    exact profile_cut_eq χ (R i) (u i) x (by
      by_cases hx : |x 0-c| ≤ a
      · exact Or.inl (hone x hx)
      · exact Or.inr (hflat i x (lt_of_not_ge hx)))
  have hs (i : I) : ContDiff ℝ ∞ (fun y => ψ y • F i y) :=
    contDiff_iff_contDiffAt.mpr (fun x => by
      by_cases hx : |x 0-c| ≤ b
      · exact hψ.contDiffAt.smul (hraw i x hx)
      · exact contDiffAt_const.congr_of_eventuallyEq (hGerm i x (lt_of_not_ge hx)))
  have hg (i : I) : ContDiff ℝ ∞ (g i) := by
    have eq : g i = (fun y => Aug.physical (ψ y • F i y)+rest) := by
      funext x
      rw [← congrFun (hEq i) x]
      simp [profile]
    rw [eq]
    exact (Aug.physical.contDiff.comp (hs i)).add contDiff_const
  have hgp (i : I) : Periods (g i) := by
    intro j x
    have e : (x+(2*Real.pi) • es j.succ) 0 = x 0 := by
      simp [es,Pi.single_apply,Fin.succ_ne_zero]
    by_cases hx : |x 0-c| ≤ b
    · simp only [g,traceCut,e,hper i j x hx]
    · have hz := hzero x (lt_of_not_ge hx).le
      simp only [g,traceCut,e,hz,zero_smul,add_zero]
  have hgval (i : I) (x : Space) : g i x ∈ Metric.closedBall rest ρ := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    change ‖rest + χ (x 0) • (u i x - rest) - rest‖ ≤ ρ
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (χ.nonneg' _)]
    by_cases hx : |x 0-c| ≤ b
    · have hu := hval i x hx
      rw [Metric.mem_closedBall,dist_eq_norm] at hu
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans hu
    · rw [hzero x (lt_of_not_ge hx).le,zero_mul]
      exact hρ
  have hTail (i : I) (z : Divergence.Point) (hz : |c|+b < |Cartesian.longitudinal 2 z|) :
      input (R i) (g i) z = base z := by
    let x := Cartesian.spaceProj 2 z
    have hx0 : Cartesian.longitudinal 2 z = x 0 := rfl
    have hx : b < |x 0-c| := by
      rw [hx0] at hz
      have h := abs_add_le (x 0-c) c
      rw [sub_add_cancel] at h
      linarith only [hz,h]
    have hcut := (hGerm i x hx).self_of_nhds
    change profile (R i) (g i) x = basePair
    exact sub_eq_zero.mp ((congrFun (hEq i) x).trans hcut)
  obtain ⟨C,hC,hCw⟩ := bump_word_bound χ
  have word (i : I) (α : List (Fin 3)) (hα : α.length ≤ 6) (x : Space) :
      ‖mixed es α (profile (R i) (g i)) x -
        mixed es α (fun _ : Space => basePair) x‖ ≤ 2^6*(C*A) := by
    have ha := Cusp.Reg.mixed_add_local (x := x) es α
      (hs i).contDiffAt (contDiffAt_const (c := basePair))
    have eq : profile (R i) (g i) = (fun y => ψ y • F i y) + (fun _ => basePair) := by
      funext y
      exact (sub_eq_iff_eq_add.mp (congrFun (hEq i) y))
    rw [eq,ha,add_sub_cancel_right]
    by_cases hx : |x 0-c| ≤ b
    · exact (Cusp.LocalConstruction.mixed_smul_local_bound α x hC hψ.contDiffAt
        (hraw i x hx) (fun β hβ => hCw β (hβ.trans hα) x)
        (fun β hβ => hword i x hx β (hβ.trans hα))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hα)
          (mul_nonneg hC hA))
    · rw [(Cusp.Germ.mixed_eventuallyEq es α (hGerm i x (lt_of_not_ge hx))).self_of_nhds]
      change ‖mixed es α (0 : Space → Aux) x‖ ≤ _
      rw [Cusp.Reg.mixed_zero]
      simp [mul_nonneg hC hA]
  obtain ⟨B,hB,hbound⟩ := uniform_budget_of_spatial_words (L := |c|+b)
    (A := 2^6*(C*A)) (by positivity) hR hg hTail hgval hslope word
  exact ⟨B,hB,g,fun i => ⟨hg i,hgp i,
    fun x hx => by simp [g,traceCut,hone x hx],hbound i⟩⟩

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_localized_trace_budget

import MHDFourCusp.TiltedFundamentalRestart

/-! Positive spatial derivatives of a smooth cutoff height are
bounded on one compact strip of the transverse torus. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.Chain Set Filter
open scoped ContDiff Topology

private abbrev es (j : Fin 3) : Space := Pi.single j 1

theorem normalPoint_periodic_to_cell (Q : Space → Prop)
    (hQ : ∀ i : Fin 2, Function.Periodic Q ((2*Real.pi) • es i.succ))
    (x : Space)
    (hc : ∀ y : FullAtlas.Y 2, (∀ i, y i ∈ Icc 0 (2*Real.pi)) → Q (normalPoint (x 0) y)) :
    Q x := by
  let X := x 0
  let pair : ℝ → ℝ → FullAtlas.Y 2 := fun a b => Fin.cases a (fun _ => b)
  let p : ℝ := 2*Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  have sx₀ (a b : ℝ) : normalPoint X (pair (a+p) b) =
      normalPoint X (pair a b)+p • es (0 : Fin 2).succ := by
    funext j
    fin_cases j <;> simp [normalPoint,pair,Pi.single_apply,es] <;> rfl
  have sx₁ (a b : ℝ) : normalPoint X (pair a (b+p)) =
      normalPoint X (pair a b)+p • es (1 : Fin 2).succ := by
    funext j
    fin_cases j <;> simp [normalPoint,pair,Pi.single_apply,es] <;> rfl
  have h₁ : Function.Periodic (fun a => Q (normalPoint X (pair a (x 2)))) p :=
    fun a => (congrArg Q (sx₀ a (x 2))).trans (hQ 0 _)
  obtain ⟨a,ha,ha'⟩ := h₁.exists_mem_Ico₀ hp (x 1)
  have h₂ : Function.Periodic (fun b => Q (normalPoint X (pair a b))) p :=
    fun b => (congrArg Q (sx₁ a b)).trans (hQ 1 _)
  obtain ⟨b,hb,hb'⟩ := h₂.exists_mem_Ico₀ hp (x 2)
  have hy : normalPoint X (pair (x 1) (x 2)) = x := by funext j; fin_cases j <;> rfl
  have hh : ∀ i, pair a b i ∈ Icc 0 p := by
    intro i
    fin_cases i
    · exact Ico_subset_Icc_self ha
    · exact Ico_subset_Icc_self hb
  rw [← hy]
  exact Eq.mpr ha' (Eq.mpr hb' (hc (pair a b) hh))

/-- No coordinate derivatives of the physical solution are needed for
this bound. It is a bound for the prescribed cutoff height alone. -/
theorem flat_periodic_height_words (R : Space → ℝ) (c r a : ℝ) (N : ℕ)
    (hs : ContDiff ℝ ∞ R) (hp : HeightPeriods R)
    (hf : ∀ x, r < |x 0-c| → R =ᶠ[𝓝 x] fun _ => a) :
    ∃ H ≥ (0:ℝ), ∀ x (β : List (Fin 3)), 0 < β.length → β.length ≤ N →
      ‖mixed es β R x‖ ≤ H := by
  let W := StripNorm.words (Fin 3) N
  let K : Set Space := Icc (normalPoint (c-r) (fun _ => 0))
    (normalPoint (c+r) (fun _ => 2*Real.pi))
  have hc : IsCompact K := isCompact_Icc
  choose M hM using fun β : List (Fin 3) =>
    hc.exists_bound_of_continuousOn (fun x _ => (StripNorm.mixed_smooth_at es β hs.contDiffAt).continuousAt.continuousWithinAt)
  let H := ∑ β ∈ W, max 0 (M β)
  refine ⟨H,Finset.sum_nonneg fun _ _ => le_max_left _ _,?_⟩
  intro x β hβ hN
  by_cases hx : r < |x 0-c|
  · have he := (Germ.mixed_eventuallyEq es β (hf x hx)).self_of_nhds
    rw [he]
    cases β with
    | nil => simp at hβ
    | cons j β =>
      rw [mixed_cons]
      have hz : Chain.directional es j (fun _ : Space => a) = 0 := by
        funext z
        simp [Chain.directional]
      rw [hz,Reg.mixed_zero]
      exact (norm_zero : ‖(0:ℝ)‖ = 0).symm ▸
        (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  · refine normalPoint_periodic_to_cell (fun x => ‖mixed es β R x‖ ≤ H) ?_ x ?_
    · intro i x'
      apply congrArg (fun n : ℝ => n ≤ H)
      rw [← congrFun (StripNorm.mixed_translate es β R ((2*Real.pi) • es i.succ)) x']
      have hper : (fun y => R (y+(2*Real.pi) • es i.succ)) = R := funext (hp i)
      rw [hper]
    · intro y hy
      have hxr := abs_le.mp (le_of_not_gt hx)
      have hmem : normalPoint (x 0) y ∈ K :=
        ⟨fun j => Fin.cases (by change c-r ≤ x 0; linarith only [hxr.1]) (fun j => (hy j).1) j,
         fun j => Fin.cases (by change x 0 ≤ c+r; linarith only [hxr.2]) (fun j => (hy j).2) j⟩
      exact ((hM β _ hmem).trans (le_max_right _ _)).trans
        (Finset.single_le_sum (fun j _ => le_max_left _ _) (StripNorm.mem_words.mpr hN))

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.flat_periodic_height_words

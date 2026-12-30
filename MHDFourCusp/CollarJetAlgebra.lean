import MHDFourCusp.CollarPullWordBound

/-! Finite jet estimates on the ordinary exterior chart. Compactness
is used only for the zeroth-order values of a composed coefficient. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary.SmoothJetBound
open Cusp Set Filter Topology
open scoped ContDiff
variable {S E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {z : S → Point} {f f' : S → Point → E} {N : ℕ}

theorem germ (h : SmoothJetBound z N f) (he : ∀ p, f' p =ᶠ[𝓝 (z p)] f p) :
    SmoothJetBound z N f' :=
  ⟨fun p => (h.1 p).congr_of_eventuallyEq (he p),
    fun α ha => (h.2 α ha).congr (fun p => (jet_congr (he p) α).self_of_nhds.symm)⟩

theorem const_family {a : S → E} (h : Bound a) :
    SmoothJetBound z N (fun p _ => a p) := by
  refine ⟨fun _ => contDiffAt_const,?_⟩
  intro α _
  cases α with
  | nil => exact h
  | cons i β =>
    refine ⟨0,le_rfl,fun p => ?_⟩
    have hs : step i (fun _ : Point => a p) = 0 := by
      funext y
      simp [step,Chain.directional]
    change ‖jet (i::β) (fun _ : Point => a p) (z p)‖ ≤ 0
    rw [jet_cons,hs]
    change ‖jet β (fun _ : Point => (0:E)) (z p)‖ ≤ 0
    rw [jet_zero,norm_zero]

theorem const (a : E) : SmoothJetBound z N (fun _ _ => a) :=
  const_family ⟨‖a‖,norm_nonneg _,fun _ => le_rfl⟩

theorem neg (h : SmoothJetBound z N f) : SmoothJetBound z N (fun p y => -f p y) :=
  h.linear (-ContinuousLinearMap.id ℝ E)

theorem sub {v : S → Point → E} (h : SmoothJetBound z N f) (hv : SmoothJetBound z N v) :
    SmoothJetBound z N (fun p y => f p y-v p y) := by
  simpa only [sub_eq_add_neg] using h.add hv.neg

theorem prod {v : S → Point → V} (h : SmoothJetBound z N f) (hv : SmoothJetBound z N v) :
    SmoothJetBound z N (fun p y => (f p y,v p y)) := by
  let Q := fun p y => (f p y,v p y)
  have hs (p : S) : ContDiffAt ℝ ∞ (Q p) (z p) := (h.1 p).prodMk (hv.1 p)
  refine ⟨hs,?_⟩
  intro α ha
  obtain ⟨A,hA,hfa⟩ := h.2 α ha
  obtain ⟨B,hB,hb⟩ := hv.2 α ha
  refine ⟨max A B,hA.trans (le_max_left _ _),fun p => ?_⟩
  have h₁ := jet_linear (hs p) (ContinuousLinearMap.fst ℝ E V) α
  have h₂ := jet_linear (hs p) (ContinuousLinearMap.snd ℝ E V) α
  change jet α (f p) (z p) = (jet α (Q p) (z p)).1 at h₁
  change jet α (v p) (z p) = (jet α (Q p) (z p)).2 at h₂
  change ‖jet α (Q p) (z p)‖ ≤ _
  rw [Prod.norm_def,← h₁,← h₂]
  exact max_le_max (hfa p) (hb p)

theorem pi {I : Type} [Fintype I] {g : I → S → Point → E}
    (h : ∀ i, SmoothJetBound z N (g i)) :
    SmoothJetBound z N (fun p y i => g i p y) := by
  classical
  let Q := fun p y i => g i p y
  have hs (p : S) : ContDiffAt ℝ ∞ (Q p) (z p) := contDiffAt_pi.mpr (fun i => (h i).1 p)
  refine ⟨hs,?_⟩
  intro α ha
  obtain ⟨C,hC,hj⟩ := Bound.uniform_finite Finset.univ
    (fun i p => jet α (g i p) (z p)) (fun i _ => (h i).2 α ha)
  refine ⟨C,hC,fun p => (pi_norm_le_iff_of_nonneg hC).mpr (fun i => ?_)⟩
  have hL := jet_linear (hs p) (ContinuousLinearMap.proj (R := ℝ) i) α
  change jet α (g i p) (z p) = (jet α (Q p) (z p)) i at hL
  change ‖(jet α (Q p) (z p)) i‖ ≤ C
  rw [← hL]
  exact hj i (Finset.mem_univ _) p

theorem comp {K : Set E} {v : E → V} (h : SmoothJetBound z N f)
    (hK : IsCompact K) (hk : ∀ p, f p (z p) ∈ K)
    (hv : ∀ x ∈ K, ContDiffAt ℝ ∞ v x) : SmoothJetBound z N (fun p => v ∘ f p) := by
  refine ⟨fun p => (hv _ (hk p)).comp _ (h.1 p),?_⟩
  intro α ha
  exact composition hK hk h.1 (fun β _ hb => h.2 β hb) hv
    (show α.count none ≤ α.count none from le_rfl) ha

theorem inv {f : S → Point → ℝ} (h : SmoothJetBound z N f)
    {a b : ℝ} (ha : 0 < a) (hr : ∀ p, f p (z p) ∈ Icc a b) :
    SmoothJetBound z N (fun p y => (f p y)⁻¹) :=
  h.comp isCompact_Icc hr (fun y hy => contDiffAt_inv ℝ (ha.trans_le hy.1).ne')

theorem all_words (h : SmoothJetBound z N f) :
    ∃ C ≥ (0:ℝ), ∀ α : Word, α.length ≤ N → ∀ p, ‖jet α (f p) (z p)‖ ≤ C :=
  uniform_words (fun _ β _ hb => h.2 β hb)

end MHDFourCusp.MHD.PressureWord.Ordinary.SmoothJetBound
end
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.SmoothJetBound.comp
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.SmoothJetBound.pi

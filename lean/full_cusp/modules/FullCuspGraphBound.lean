import FullCuspPhysical

/-!
# Uniform bound on every component of the physical graph

A projection of norm at most one has the same clock estimate as the
spacing. At each word and point use a functional attaining the norm of
that derivative. The scalar bound was uniform in the functional.
-/

namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent JetCalc
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}


theorem JetCalc.project_word {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Z →L[ℝ] F) {q : Coord → Z} {x : Coord} {n : ℕ}
    {α : List (Cartesian.Index 2)}
    (h : ContDiffAt ℝ n q x) (hα : α.length ≤ n) :
    mixed dir α (L ∘ q) x = L (mixed dir α q x) := by
  induction α generalizing n q with
  | nil => rfl
  | cons i α ih =>
    cases n with
    | zero => simp at hα
    | succ n =>
      have diff : ContDiffAt ℝ n (directional dir i q) x :=
        (h.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const
      rw [mixed_cons,mixed_cons,← ih diff (Nat.le_of_succ_le_succ hα)]
      apply (Germ.mixed_eventuallyEq dir α _).eq_of_nhds
      filter_upwards [h.eventually (by simp)] with p hp
      exact DFunLike.congr_fun
        ((L.hasFDerivAt.comp p (hp.differentiableAt (by simp)).hasFDerivAt).fderiv) (dir i)

theorem FrameData.graph_bound (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) :
    ∃ K > (0:ℝ), ∀ {δ : ℝ} {J : Init E} {i : Parameter δ}
      (c : Cut b J i) (m : c.graph.Graph), 160*Plane.T w x₀ *δ ≤ τ →
      ∀ y, ∀ t ∈ Icc (baseTime w x₀ τ) (c.H y),
      ∀ a ∈ Ioo (-g.ref.r) g.ref.r,
      ContDiffAt ℝ 12 (reflectedGraph m ∘ tilted i.d) (t,y,a) ∧
      ∀ α : List (Cartesian.Index 2), α.length ≤ 12 →
        ‖mixed dir α (reflectedGraph m ∘ tilted i.d) (t,y,a)‖ ≤ K := by
  obtain ⟨K,hK,test⟩ := b.native_bound hτ hT
  refine ⟨K,hK,?_⟩
  intro δ J i c m narrow y t ht a ha
  let q := reflectedGraph m ∘ tilted i.d
  have smooth : ContDiffAt ℝ 12 q (t,y,a) := by
    have hn := c.native_closed hτ hT narrow y t ht
    have hF : ContDiffAt ℝ 12 (reflectedGraph m) (tilted i.d (t,y,a)) :=
      reflectedGraph_regular m hn ha y
    have pos : 0 < 1+i.d y := by linarith [(Cut.initial_margin (i := i) hτ hT narrow y).1]
    apply hF.comp
    have sm : ContDiffAt ℝ 12 (fun p : Coord => 1+i.d p.2.1) (t,y,a) :=
      contDiffAt_const.add ((show ContDiff ℝ 12 i.d by simpa using contDiff_infty.mp i.smooth 12).comp
        (contDiff_fst.comp contDiff_snd)).contDiffAt
    exact (contDiffAt_fst.div sm pos.ne').prodMk contDiffAt_snd
  refine ⟨smooth,?_⟩
  intro α hα
  obtain ⟨L,hL,eq⟩ := exists_dual_vector'' ℝ (mixed dir α q (t,y,a))
  have leL : ∀ v, |L v| ≤ ‖v‖ := by
    intro v
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have jet : c.IntervalJet m L (L ∘ reflectedGraph m) := by
    intro s hs z x hx
    refine ⟨L.contDiff.contDiffAt.comp _ (reflectedGraph_regular m hs hx z),?_⟩
    intro β hβ
    exact reflectedGraph_project m L hs hx z hβ
  have estimate : |mixed dir α (L ∘ q) (t,y,a)| ≤ K :=
    (test c m leL jet narrow y t ht a ha).2 α hα
  rw [project_word (n := 12) L (by simpa using smooth) hα,eq,RCLike.ofReal_real_eq_id,id_eq,abs_of_nonneg (norm_nonneg _)] at estimate
  exact estimate

end
end Cusp.FullClock

#print axioms Cusp.FullClock.FrameData.graph_bound

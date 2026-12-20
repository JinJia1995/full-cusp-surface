import FullCuspGraphPlane

/-!
# The physical amplitude graph on the full closed strip

The constants in both statements are independent of the perturbation.
Changing from native time to physical time initially costs one uniform
bound. The comparison with the flat chart is then made in physical time.
Only the last interval, of length bounded by a multiple of the original
perturbation, needs that bound.
-/
namespace Cusp.FullClock
open Set Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent FullGraph
open JetCalc FullAtlas FullAtlas.Cuts
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

omit [FiniteDimensional ℝ E] in
theorem FrameData.width_mono (b : FrameData g N center radius τ)
    {slow u : ℝ} (hs : 0 < slow) (h : slow ≤ u) : b.width u ≤ b.width slow := by
  have hC := b.pos
  have hc := g.ref.positive
  exact div_le_div_of_nonneg_left (by positivity) hs h

theorem FrameData.graph_errors (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (slow : ℝ) (hs : 0 < slow) :
    ∃ K > (0:ℝ), ∀ {δ : ℝ} {J : Init E} (_hδ : 0 < δ)
      {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
      {k : Cuts (Parameter δ) 2 E}, Matches b c m k.toSeparate →
      160*Plane.T w x₀*δ ≤ τ → WeakPerturbation N per center radius J →
      ∀ G : Geometry k, slow ≤ G.a → k.Covered →
      ∀ i y, ∀ t ∈ Icc k.b (k.H i y), ∀ a ∈ Ioo (-k.R) k.R,
      ∀ α : Word, α.length ≤ 10 →
        ‖mixed dir α (physical (c i) (m i)) (t,y,a) - mixed dir α (plane g) (t,y,a)‖ ≤
          K * size N center radius J := by
  obtain ⟨K,hK,test⟩ := pieces_uniform b hτ hT
  obtain ⟨C,hC,control⟩ := FullGraph.plane_bound g (4*Plane.T w x₀)
  let L := ‖project E‖*(b.C*g.ref.c)
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg (project E)) (mul_nonneg b.pos.le g.ref.positive.le)
  have hw := b.width_nonneg hs
  refine ⟨L+(K+C)*b.width slow+1,by positivity,?_⟩
  intro δ J hδ c m k M narrow orig G hG v i y t ht a ha α hw'
  let h := baseline hδ c m hτ hT narrow orig G M.top M.pos
  have p := test M narrow
  have bound (j : Parameter δ) (z : Plane) (u : ℝ) (hu : u ∈ Icc k.b (k.H j z))
      (x : ℝ) (hx : x ∈ Ioo (-k.R) k.R) (β : Word) (hβ : β.length ≤ 11) :
      ‖mixed dir β (plane g) (u,z,x)‖ ≤ C :=
    control _ hβ _ ((c j).time_box hτ hT narrow z u (in_time M hu)) z x (in_label M hx)
  have small (z : Plane) (u : ℝ) (hu : u ∈ Icc k.b h.Tf)
      (x : ℝ) (hx : x ∈ Ioo (-k.R) k.R) (β : Word) (hβ : β.length ≤ 10) :
      ‖mixed dir β (physical (c h.base) (m h.base)) (u,z,x) - mixed dir β (plane g) (u,z,x)‖ ≤
        L*h.ε := by
    rw [← h.flat z] at hu
    exact flat_error (c (flat hδ)) (m (flat hδ)) hτ hT narrow orig z u
      (in_time M hu) x (in_label M hx) hβ
  have smooth : ContDiff ℝ 12 (plane g) := by simpa using contDiff_infty.mp (plane_smooth g) 12
  apply (p.close v h hK.le hC.le smooth bound small i y ht ha hw').trans
  apply mul_le_mul_of_nonneg_right _ h.size
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (b.width_mono hs hG)
    (add_nonneg hK.le hC.le)) L).trans (le_add_of_nonneg_right zero_le_one)


theorem FrameData.graph_uniform (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (slow : ℝ) (hs : 0 < slow) :
    ∃ K > (0:ℝ), ∀ {δ : ℝ} {J : Init E} (_hδ : 0 < δ)
      {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
      {k : Cuts (Parameter δ) 2 E}, Matches b c m k.toSeparate →
      160*Plane.T w x₀*δ ≤ τ → WeakPerturbation N per center radius J →
      ∀ G : Geometry k, slow ≤ G.a → ∀ v : k.Covered,
        ClosedJets v (plane g) G.r (K * size N center radius J) := by
  obtain ⟨K,hK,est⟩ := b.graph_errors hτ hT slow hs
  obtain ⟨_,_,test⟩ := pieces_uniform b hτ hT
  refine ⟨K,hK,?_⟩
  intro δ J hδ c m k M narrow orig G hG v
  exact (test M narrow).closedJets v G (est hδ M narrow orig G hG v)

omit [FiniteDimensional ℝ E] in
theorem Cut.angular_pair (c : Cut b J i) (m : c.graph.Graph)
    (x : Coord) (reg : ContDiffAt ℝ 12 (FullGraph.physical c m) x)
    (α : Word) (hw : α.length ≤ 10) (ang : ∃ j : Fin 2, some j.succ ∈ α)
    {L : ℝ} (err : ‖mixed dir α (FullGraph.physical c m) x - mixed dir α (plane g) x‖ ≤ L) :
    |mixed dir α (c.Jphys m) x| ≤ L ∧ |mixed dir α (c.Pphys m) x| ≤ L := by
  let J₁ : Triple E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (E × ℝ))
  let P₁ : Triple E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (E × ℝ)
  rw [plane_transverse g ang,sub_zero] at err
  have hw' := hw.trans (by decide : 10 ≤ 12)
  change |mixed dir α (J₁ ∘ FullGraph.physical c m) x| ≤ L ∧ |mixed dir α (P₁ ∘ FullGraph.physical c m) x| ≤ L
  rw [project_word J₁ (n := 12) reg hw',project_word P₁ (n := 12) reg hw',
    ← Real.norm_eq_abs,← Real.norm_eq_abs]
  let z := mixed dir α (FullGraph.physical c m) x
  exact ⟨(norm_snd_le z.2).trans ((norm_snd_le z).trans err),(norm_fst_le z).trans err⟩

theorem FrameData.angular_uniform (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (slow : ℝ) (hs : 0 < slow) :
    ∃ K > (0:ℝ), ∀ {δ : ℝ} {J : Init E} (_hδ : 0 < δ)
      {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
      {k : Cuts (Parameter δ) 2 E}, Matches b c m k.toSeparate →
      160*Plane.T w x₀*δ ≤ τ → WeakPerturbation N per center radius J →
      ∀ G : Geometry k, slow ≤ G.a → k.Covered →
      ∀ i y, ∀ t ∈ Icc k.b (k.H i y), ∀ a ∈ Ioo (-k.R) k.R,
      ∀ α : Word, α.length ≤ 10 → (∃ j : Fin 2, some j.succ ∈ α) →
        |mixed dir α ((c i).Jphys (m i)) (t,y,a)| ≤ K * size N center radius J ∧
        |mixed dir α ((c i).Pphys (m i)) (t,y,a)| ≤ K * size N center radius J := by
  obtain ⟨K,hK,est⟩ := b.graph_errors hτ hT slow hs
  obtain ⟨_,_,test⟩ := pieces_uniform b hτ hT
  refine ⟨K,hK,?_⟩
  intro δ J hδ c m k M narrow orig G hG v i y t ht a ha α hw ang
  exact (c i).angular_pair (m i) (t,y,a) ((test M narrow).regular i y t ht a ha)
    α hw ang (est hδ M narrow orig G hG v i y t ht a ha α hw)

end
end Cusp.FullClock

#print axioms Cusp.FullClock.FrameData.graph_uniform
#print axioms Cusp.FullClock.FrameData.angular_uniform


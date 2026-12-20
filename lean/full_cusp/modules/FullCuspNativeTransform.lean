import FullCuspTransverse

/-!
# Position or spacing as a scalar field near a closed cut

The estimates only use the jet of the native field on the strip.
Any extension across its top with those jets gives the same values
and derivatives there. The time clamp used to extend the position
continuously is never differentiated at the upper face.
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

namespace Cut

variable (c : Cut b J i) (m : c.graph.Graph)

def IntervalJet (π : Frame.Q (Fin 2) (V E) × ℝ → ℝ) (F : Coord → ℝ) : Prop :=
  ∀ s ∈ Ioc (Plane.T w x₀-τ) c.S, ∀ y : Plane, ∀ a ∈ Ioo (-g.ref.r) g.ref.r,
    ContDiffAt ℝ 12 F (s,y,a) ∧
    ∀ α : List (Cartesian.Index 2), α.length ≤ 12 →
      mixed dir α F (s,y,a) = π (liftJet m α (s,y,a))

omit [InnerProductSpace ℝ E] in
theorem component_le (v : Frame.Q (Fin 2) (V E) × ℝ) :
    |v.1.2.1.1| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le v.1.2.1).trans ((norm_fst_le v.1.2).trans
    ((norm_snd_le v.1).trans (norm_fst_le v)))

theorem first_J (t : ℝ) (y : Plane) (a : ℝ) :
    c.P m 1 t y a = (c.entry m [] t y a).1.2.1.1 :=
  (m.spacing (c.coord_bounds t y a) (cell g.ref.width per_pos y a)).2.2

theorem native_word {π : Frame.Q (Fin 2) (V E) × ℝ → ℝ} {F : Coord → ℝ}
    (H : c.IntervalJet m π F)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r)
    (α : List (Cartesian.Index 2)) (hα : α.length ≤ 12) :
    mixed dir α F (tilted i.d (t,y,a)) = π (c.entry m α t y a) := by
  have hn := c.native_closed hτ hT narrow y t ht
  unfold entry
  rw [c.coord_eq t y a (Ioc_subset_Icc_self hn)]
  exact (H _ hn y a ha).2 α hα

theorem native_value {F : Coord → ℝ} (H : c.IntervalJet m (fun v => v.1.2.1.1) F)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r) :
    (F ∘ tilted i.d) (t,y,a) = c.P m 1 t y a := by
  rw [first_J]
  exact c.native_word m H hτ hT narrow y t ht a ha [] (by decide)

theorem native_smooth {π : Frame.Q (Fin 2) (V E) × ℝ → ℝ} {F : Coord → ℝ}
    (H : c.IntervalJet m π F)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r) :
    ContDiffAt ℝ 12 (F ∘ tilted i.d) (t,y,a) := by
  have hn := c.native_closed hτ hT narrow y t ht
  have hF : ContDiffAt ℝ 12 F (tilted i.d (t,y,a)) := (H _ hn y a ha).1
  have pos : 0 < 1+i.d y := by linarith [(initial_margin (i := i) hτ hT narrow y).1]
  apply hF.comp
  have smooth : ContDiffAt ℝ 12 (fun p : Coord => 1+i.d p.2.1) (t,y,a) :=
    contDiffAt_const.add ((show ContDiff ℝ 12 i.d by simpa using contDiff_infty.mp i.smooth 12).comp
      (contDiff_fst.comp contDiff_snd)).contDiffAt
  exact (contDiffAt_fst.div smooth pos.ne').prodMk contDiffAt_snd

theorem native_time {F : Coord → ℝ} (H : c.IntervalJet m (fun v => v.1.2.1.1) F)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r) :
    fderiv ℝ (F ∘ tilted i.d) (t,y,a) (1,0) =
      (c.entry m [none] t y a).1.2.1.1 / (1+i.d y) := by
  have hG := (c.native_smooth m H hτ hT narrow y t ht a ha).differentiableAt (by norm_num)
  have hn := c.native_closed hτ hT narrow y t ht
  have hF := (H _ hn y a ha).1.differentiableAt (by norm_num)
  have hpath : HasDerivAt (fun u : ℝ => (u,y,a)) (dir none) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (y,a))
  have hline : HasDerivAt (fun u : ℝ => (u/(1+i.d y),y,a)) ((1/(1+i.d y)) • dir none) t := by
    simpa [dir] using (((hasDerivAt_id' t).div_const (1+i.d y)).prodMk
      (hasDerivAt_const t (y,a)))
  have other := hF.hasFDerivAt.comp_hasDerivAt t hline
  have eq := (hG.hasFDerivAt.comp_hasDerivAt t hpath).unique other
  rw [map_smul,smul_eq_mul,one_div,inv_mul_eq_div] at eq
  rw [← c.native_word m H hτ hT narrow y t ht a ha [none] (by decide)]
  exact eq

end Cut

/-- Uniform through the upper face, with no smallness needed in the
twelve derivatives. The same clock change is used for every label. -/
theorem FrameData.native_bound (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) :
    ∃ K > (0:ℝ), ∀ {δ : ℝ} {J : Init E} {i : Parameter δ}
      (c : Cut b J i) (m : c.graph.Graph) {F : Coord → ℝ}
      {π : Frame.Q (Fin 2) (V E) × ℝ → ℝ},
      (∀ v, |π v| ≤ ‖v‖) → c.IntervalJet m π F →
      160*Plane.T w x₀ *δ ≤ τ → ∀ y, ∀ t ∈ Icc (baseTime w x₀ τ) (c.H y),
      ∀ a ∈ Ioo (-g.ref.r) g.ref.r,
      ContDiffAt ℝ 12 (F ∘ tilted i.d) (t,y,a) ∧
      ∀ α : List (Cartesian.Index 2), α.length ≤ 12 →
        |mixed dir α (F ∘ tilted i.d) (t,y,a)| ≤ K := by
  obtain ⟨C,hC,entry⟩ := b.entry_bound
  obtain ⟨M,hM,clock⟩ := uniform_delay_order 12 (4*Plane.T w x₀) g.ref.r
  refine ⟨budget C M 12,hC.trans_le (budget_ge hC.le hM.le _),?_⟩
  intro δ J i c m F π leπ H narrow y t ht a ha
  have sm : δ ≤ 1/12 := by apply le_of_mul_le_mul_left _ (hτ.trans hT); linarith
  have ht' := c.time_box hτ hT narrow y t ht
  have delay := clock sm i t y a ht' (Ioo_subset_Icc_self ha)
  have native : Control 12 C F (tilted i.d (t,y,a)) := by
    refine ⟨?_,?_⟩
    · exact (H _ (c.native_closed hτ hT narrow y t ht) y a ha).1
    intro α hα
    rw [c.native_word m H hτ hT narrow y t ht a ha α hα]
    exact (leπ _).trans (entry c m α hα t y a)
  refine ⟨c.native_smooth m H hτ hT narrow y t ht a ha,?_⟩
  rw [tilted_shift] at native ⊢
  exact (native.compose delay).bound

/-- For the flat clock the physical and native times coincide. Only
the perturbation contributes to any derivative containing a y letter. -/
theorem Cut.native_flat {hδ : 0 < δ} (c : Cut b J (flat hδ)) (m : c.graph.Graph)
    {F : Coord → ℝ} (H : c.IntervalJet m (fun v => v.1.2.1.1) F)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r)
    (α : List (Cartesian.Index 2)) (hα : α.length ≤ 12) (ang : ∃ j : Fin 2, some j.succ ∈ α) :
    |mixed dir α (F ∘ tilted (flat hδ).d) (t,y,a)| ≤ b.ξ J (flat hδ) * (g.ref.c/100) := by
  have flat_eq : tilted (flat hδ).d = id := by
    ext x <;> simp [tilted]
  have eq := c.native_word m H hτ hT narrow y t ht a ha α hα
  rw [flat_eq,id_eq] at eq
  rw [flat_eq,Function.comp_id,eq]
  apply (component_le _).trans
  have hn := Ioc_subset_Icc_self (c.native_closed hτ hT narrow y t ht)
  have close := m.close (w := α) hα hn (cell g.ref.width per_pos y a)
  rw [plane_angular_zero g ang,Pi.zero_apply,sub_zero] at close
  unfold entry
  rw [c.coord_eq t y a hn]
  exact close

end
end Cusp.FullClock
#print axioms Cusp.FullClock.FrameData.native_bound
#print axioms Cusp.FullClock.Cut.native_time
#print axioms Cusp.FullClock.Cut.native_flat

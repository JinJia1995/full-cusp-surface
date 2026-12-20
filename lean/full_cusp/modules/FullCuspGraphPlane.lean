import FullCuspGraphBound
import FullCuspGraphGlue
import FullCuspMatches
import FullCuspTouch

/-!
# The triple of physical graph variables on one cut

The zeroth component of the augmented state is projected onto the
original state. The spacing and the position require no rescaling.
The projection is fixed once the state space is fixed. All constants
are chosen before choosing any perturbation or tilted clock.
-/
namespace Cusp.FullGraph
open Set Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent FullClock
open FullClock.JetCalc FullAtlas FullAtlas.Cuts
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}
  {α : Word}

abbrev Payload (E : Type) := Frame.Q (Fin 2) (V E) × ℝ

def project (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Payload E →L[ℝ] Triple E :=
  let q := ContinuousLinearMap.fst ℝ (Frame.Q (Fin 2) (V E)) ℝ
  let state := FullShear.Aug.physical.comp ((ContinuousLinearMap.fst ℝ (V E) _).comp q)
  let spacing := (ContinuousLinearMap.fst ℝ ℝ _).comp ((Frame.G (Fin 2) (V E)).comp q)
  (ContinuousLinearMap.snd ℝ _ _).prod (state.prod spacing)

theorem project_eq (v : Payload E) :
    project E v = (v.2,FullShear.Aug.physical v.1.1,v.1.2.1.1) := rfl

def plane (g : Setup A D B Ω f w x₀ ℓ) (x : Coord) : Triple E :=
  (g.ref.track x.1 x.2.2, f (g.ref.ξ x.2.2),
    deriv g.ref.ξ x.2.2 + x.1 * deriv (w ∘ g.ref.ξ) x.2.2)

def paper (g : Setup A D B Ω f w x₀ ℓ) :=
  background g.ref (time 2) (Cartesian.longitudinal 2)

theorem plane_eq (g : Setup A D B Ω f w x₀ ℓ) :
    plane g = project E ∘ (paper g ∘ pointL) := by
  funext x
  simp only [Function.comp_apply,project_eq,pointL_eq,plane]
  have t : time 2 (point x) = x.1 := point_time x
  have a : Cartesian.longitudinal 2 (point x) = x.2.2 := point_label x
  simp only [paper,background,StripNorm.join,planePosition,planeState,t,a,Function.comp_apply,
    FullShear.Aug.physical_lift]
  rfl

theorem paper_smooth (g : Setup A D B Ω f w x₀ ℓ) : ContDiff ℝ ∞ (paper g) :=
  smooth_background g.wave

theorem plane_smooth (g : Setup A D B Ω f w x₀ ℓ) : ContDiff ℝ ∞ (plane g) := by
  rw [plane_eq]
  exact (project E).contDiff.comp ((paper_smooth g).comp pointL.contDiff)

theorem mixed_point {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Space 2 → Z} (h : ContDiff ℝ ∞ F) (α : Word) :
    mixed dir α (F ∘ pointL) = mixed e α F ∘ pointL := by
  induction α generalizing F with
  | nil => rfl
  | cons i α ih =>
    have hi : directional dir i (F ∘ pointL) = directional e i F ∘ pointL := by
      funext x
      rw [directional,((h.differentiable (by simp) _).hasFDerivAt.comp x
        pointL.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,point_dir]
      rfl
    rw [mixed_cons,mixed_cons,hi]
    exact ih (Composition.smooth e [i] h)

theorem plane_word (g : Setup A D B Ω f w x₀ ℓ) (α : Word) (x : Coord) :
    mixed dir α (plane g) x = project E (mixed e α (paper g) (point x)) := by
  rw [plane_eq,project_word _ (n := α.length)
    (contDiff_infty.mp ((paper_smooth g).comp pointL.contDiff) _).contDiffAt le_rfl,
    mixed_point (paper_smooth g), Function.comp_apply,pointL_eq]

theorem plane_transverse (g : Setup A D B Ω f w x₀ ℓ)
    (hy : ∃ j : Fin 2, some j.succ ∈ α) (x : Coord) :
    mixed dir α (plane g) x = 0 := by
  rw [plane_word,paper,plane_angular_zero g hy,Pi.zero_apply,map_zero]

theorem plane_cell (g : Setup A D B Ω f w x₀ ℓ) (α : Word)
    (t : ℝ) (y : Plane) (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
    mixed dir α (plane g) (t,y,a) = project E (mixed e α (paper g)
      ((axes g.ref.width per per_pos).point t (cell g.ref.width per_pos y a))) := by
  have hper (j : Fin 2) : Function.Periodic (paper g) (per j • e (some j.succ)) := by
    intro x
    simp [paper,background,StripNorm.join,planeState,planePosition,Cartesian.longitudinal,
      Cartesian.time,e,Pi.single_apply]
  rw [plane_word]
  exact congrArg (project E) (periodic_event g.ref.width per_pos _
    (fun j => Reg.level_periodic_word (hper j) e α) t y a ha)

theorem plane_bound (g : Setup A D B Ω f w x₀ ℓ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : Word, α.length ≤ 11 →
      ∀ t ∈ Icc (-R) R, ∀ y : Plane, ∀ a ∈ Ioo (-g.ref.r) g.ref.r,
        ‖mixed dir α (plane g) (t,y,a)‖ ≤ C := by
  let X := Icc (-R) R × Icc (lower g.ref.r) (upper g.ref.r per)
  let ax := axes g.ref.width per per_pos
  let H := fun (v : Word) (x : X) =>
    ‖project E (mixed e v (paper g) (ax.point x.1 x.2))‖
  have bd (v : Word) (_ : v.length ≤ 11) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, H v x ≤ L * 1 := by
    have cont : Continuous (fun x : X => project E (mixed e v (paper g) (ax.point x.1 x.2))) :=
      (project E).continuous.comp ((Composition.smooth e v (paper_smooth g)).continuous.comp
        (ax.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
    exact ⟨max L 0,le_max_right _ _,fun x => by
      rw [mul_one];exact (hL x (mem_univ _)).trans (le_max_left _ _)⟩
  obtain ⟨C,hC,h⟩ := Composition.uniform_words (N := 11) (fun _ => zero_le_one) H bd
  refine ⟨C+1,by positivity,?_⟩
  intro v hv t ht y a ha
  rw [plane_cell g v t y a (Ioo_subset_Icc_self ha)]
  exact (h v hv (⟨t,ht⟩,cell g.ref.width per_pos y a)).trans (by linarith)

def physical (c : Cut b J i) (m : c.graph.Graph) : Coord → Triple E :=
  project E ∘ (reflectedGraph m ∘ tilted i.d)

theorem physical_eq (c : Cut b J i) (m : c.graph.Graph)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y)) (a : ℝ) :
    physical c m (t,y,a) = (c.P m 0 t y a,c.Q m 0 t y a,c.P m 1 t y a) := by
  have hn := c.native_closed hτ hT narrow y t ht
  rw [physical,Function.comp_apply,Function.comp_apply,project_eq]
  apply Prod.ext (c.Pphys_eq m hτ hT narrow y t ht a)
  apply Prod.ext _ (c.Jphys_eq m hτ hT narrow y t ht a)
  change FullShear.Aug.physical (reflectedGraph m (tilted i.d (t,y,a))).1.1 = _
  rw [show tilted i.d (t,y,a) = (t/(1+i.d y),y,a) from rfl,reflectedGraph_value m hn]
  unfold Cut.Q Cut.entry
  rw [c.coord_eq t y a (Ioc_subset_Icc_self hn)]
  rfl

theorem flat_error [FiniteDimensional ℝ E] {hδ : 0 < δ}
    (c : Cut b J (flat hδ)) (m : c.graph.Graph)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (orig : WeakPerturbation N per center radius J)
    (y : Plane) (t : ℝ) (ht : t ∈ Icc (baseTime w x₀ τ) (c.H y))
    (a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r) (hw : α.length ≤ 10) :
    ‖mixed dir α (physical c m) (t,y,a) - mixed dir α (plane g) (t,y,a)‖ ≤
      (‖project E‖ * (b.C*g.ref.c)) * size N center radius J := by
  have flat_eq : tilted (flat hδ).d = id := by
    ext x <;> simp [tilted]
  have hn := c.native_closed hτ hT narrow y t ht
  simp only [flat_d,add_zero,div_one] at hn
  have hw' := hw.trans (by decide : 10 ≤ 12)
  rw [physical,flat_eq,Function.comp_id,Function.comp_def,reflectedGraph_project m (project E) hn ha y hw',
    plane_cell g α t y a (Ioo_subset_Icc_self ha),← map_sub]
  have hc := m.close hw' (Ioc_subset_Icc_self hn) (cell g.ref.width per_pos y a)
  apply ((project E).le_opNorm _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he := mul_le_mul_of_nonneg_right (b.flat_bound orig hδ) g.ref.positive.le
  exact hc.trans (by linarith only [he])


variable {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
  {k : Cuts (Parameter δ) 2 E}

theorem in_label (M : Matches b c m k.toSeparate) {a : ℝ}
    (ha : a ∈ Ioo (-k.R) k.R) : a ∈ Ioo (-g.ref.r) g.ref.r := by
  rw [M.rad] at ha
  exact ⟨(neg_lt_neg g.win.small).trans ha.1,ha.2.trans g.win.small⟩

theorem in_time (M : Matches b c m k.toSeparate) {t : ℝ} {y : Plane}
    (ht : t ∈ Icc k.b (k.H i y)) : t ∈ Icc (baseTime w x₀ τ) ((c i).H y) := by
  rw [M.top,M.base] at ht
  exact ht

theorem pieces_uniform (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) :
    ∃ K > (0:ℝ), ∀ {δ : ℝ} {J : Init E}
      {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
      {k : Cuts (Parameter δ) 2 E}, Matches b c m k.toSeparate →
      160*Plane.T w x₀*δ ≤ τ → Pieces k (fun i => physical (c i) (m i)) K := by
  obtain ⟨K,hK,h⟩ := b.graph_bound hτ hT
  refine ⟨‖project E‖*K+1,by positivity,?_⟩
  intro δ J c m k M narrow
  constructor
  · intro i y t ht a _
    rw [M.pos,M.state]
    exact physical_eq (c i) (m i) hτ hT narrow y t (in_time M ht) a
  · intro i y t ht a ha
    exact (project E).contDiff.contDiffAt.comp _
      (h (c i) (m i) narrow y t (in_time M ht) a (in_label M ha)).1
  · intro i y t ht a ha α hw
    have hf := h (c i) (m i) narrow y t (in_time M ht) a (in_label M ha)
    have hw' := hw.trans (by decide : 11 ≤ 12)
    dsimp only [physical]
    rw [project_word _ (n := 12) hf.1 hw']
    exact ((project E).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (hf.2 α hw') (norm_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))

end
end Cusp.FullGraph

#print axioms Cusp.FullGraph.pieces_uniform
#print axioms Cusp.FullGraph.plane_bound
#print axioms Cusp.FullGraph.flat_error


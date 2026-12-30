import MHDFourCusp.GraphUnion
import MHDFourCusp.RaisedRays
import MHDFourCusp.PhysicalEndpoint

/-!
# Four terminal rays of one plane solution

At each position the highest of the four open subgraphs covers the
whole vertical segment below it. Uniqueness on backward cones gives
a common solution on their union. The inverse labels agree as well,
so a regular incoming characteristic retains its physical position,
spacing and amplitudes. A singular limit on any of the four subgraphs
must lie on the boundary of the union.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD
open PlaneFlow (Point Below Slope)
open PlaneRays (Background X α)
open Interaction (graph)
open scoped ContDiff

variable {T : Family → ℝ → ℝ} {U : Family → PlaneRays.Profile}
  {K : Set State} {ε : ℝ} {W : PlaneRays.Profile}
  {i j : Family} {z : Point} {a τ x v : ℝ} {u : State} {w : Family → ℝ}

def unionTop (T : Family → ℝ → ℝ) (x : ℝ) :=
  Finset.univ.sup' ⟨Family.leftFast,Finset.mem_univ _⟩ (fun i => T i x)

theorem le_unionTop (T : Family → ℝ → ℝ) (i : Family) (x : ℝ) : T i x ≤ unionTop T x :=
  Finset.le_sup' (fun j => T j x) (Finset.mem_univ i)

theorem below_unionTop : Below (unionTop T) z ↔ ∃ i, Below (T i) z := by
  constructor
  · intro h
    by_contra! hn
    refine (not_le.mpr h.2) ?_
    unfold unionTop
    rw [Finset.sup'_le_iff]
    exact fun i _ => le_of_not_gt (fun he => hn i ⟨h.1,he⟩)
  · rintro ⟨i,h⟩
    exact ⟨h.1,h.2.trans_le (le_unionTop T i _)⟩

theorem unionTop_slope (ht : ∀ i, Slope (T i)) : Slope (unionTop T) := by
  intro x y
  rw [sub_le_iff_le_add]
  unfold unionTop
  rw [Finset.sup'_le_iff]
  intro i _
  exact (sub_le_iff_le_add.mp (ht i x y)).trans (add_le_add le_rfl (le_unionTop T i y))

structure JoinedPlane (T : Family → ℝ → ℝ) (U : Family → PlaneRays.Profile)
    (ε : ℝ) (K : Set State) (W : PlaneRays.Profile) : Prop where
  part : ∀ i, Regular (T i) (U i) ε
  part_bg : ∀ i, Background (T i) (U i) 1 K
  regular : Regular (unionTop T) W ε
  bg : Background (unionTop T) W 1 K

theorem join_plane (reg : ∀ i, Regular (T i) (U i) ε)
    (bg : ∀ i, Background (T i) (U i) 1 K) :
    ∃ W, JoinedPlane T U ε K W := by
  have hs := unionTop_slope (fun i => (reg i).slope)
  have hp (x : ℝ) : 0 < unionTop T x :=
    ((reg .leftFast).datum.below x).2.trans_le (le_unionTop T .leftFast x)
  have cover (z : Point) (hz : Below (unionTop T) z) : ∃ u, Live ε K z u := by
    obtain ⟨i,hi⟩ := below_unionTop.mp hz
    exact ⟨U i z,T i,U i,reg i,bg i,hi,rfl⟩
  obtain ⟨W,hW⟩ := regular_union hs hp cover
  have agree (i : Family) (z : Point) (hz : Below (unionTop T) z) (hi : Below (T i) z) :
      W z = U i z :=
    ((bg i).agree_of_physical hW.slope hW.physical hi hz
      (fun y _ => ((reg i).datum.initial y).trans (hW.datum.initial y).symm)).symm
  refine ⟨W,reg,bg,hW,hs,hW.physical,hW.smooth,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := below_unionTop.mp hz
    rw [agree i z hz hi]
    exact (bg i).states z hi
  · intro j z hz
    obtain ⟨i,hi⟩ := below_unionTop.mp hz
    rw [PlaneRays.speed,agree i z hz hi]
    exact (bg i).bound j z hi

namespace JoinedPlane

variable (h : JoinedPlane T U ε K W)
include h

theorem initial (i : Family) (x : ℝ) : U i (0,x) = W (0,x) :=
  ((h.part i).datum.initial x).trans (h.regular.datum.initial x).symm

theorem field (hz : Below (T i) z) : U i z = W z :=
  (h.part_bg i).agree h.bg hz (below_unionTop.mpr ⟨i,hz⟩) (fun y _ => h.initial i y)

theorem field_germ (hz : Below (T i) z) (ht : 0 < z.1) : U i =ᶠ[𝓝 z] W :=
  (h.part_bg i).field_germ h.bg hz (below_unionTop.mpr ⟨i,hz⟩) ht (h.initial i)

theorem label (hz : Below (T i) z) (j : Family) : α (U i) j z = α W j z :=
  (h.part_bg i).label_eq h.bg hz (below_unionTop.mpr ⟨i,hz⟩) (h.initial i) j

theorem chart (hz : Below (T i) z) (ht : 0 < z.1) (j : Family) :
    X (U i) j =ᶠ[𝓝 (z.1,α (U i) j z)] X W j :=
  (h.part_bg i).chart_germ h.bg hz (below_unionTop.mpr ⟨i,hz⟩) ht (h.initial i) j

variable {t : ℝ}

theorem ray_chart (ha : Attained (T i) (U i) j t a) (ht : 0 < t) :
    X (U i) j =ᶠ[𝓝 (t,a)] X W j := by
  have he := h.chart ha.below ht j
  rw [ha.inverse] at he
  exact he

theorem ray_event (ha : Attained (T i) (U i) j t a) :
    graph (X (U i) j) (t,a) = graph (X W j) (t,a) := by
  have hinv := (h.label ha.below j).symm.trans ha.inverse
  have he := h.bg.event_end j (below_unionTop.mpr ⟨i,ha.below⟩)
  change graph (X W j) (t,α W j (t,X (U i) j (t,a))) = graph (X (U i) j) (t,a) at he
  rw [hinv] at he
  exact he.symm

theorem attained (ha : Attained (T i) (U i) j t a) :
    Attained (unionTop T) W j t a := by
  have he : (t,X (U i) j (t,a)) = (t,X W j (t,a)) := h.ray_event ha
  have hb := below_unionTop.mpr (show ∃ k, Below (T k) (t,X (U i) j (t,a)) from ⟨i,ha.below⟩)
  have hi := (h.label ha.below j).symm.trans ha.inverse
  rw [he] at hb hi
  have hc := h.bg.characteristic j hb
  have ht := (h.bg.velocity j).travel hb
  change PlaneFlow.Travel (PlaneRays.speed W j) t (α W j (t,X W j (t,a))) (X W j (t,a)) at ht
  rw [hi] at hc ht
  exact ⟨hb,hi,ht,hc⟩

theorem ray_spacing (ha : Attained (T i) (U i) j t a) (ht : 0 < t) :
    Interaction.spacing (X (U i) j) (t,a) = Interaction.spacing (X W j) (t,a) := by
  unfold Interaction.spacing
  rw [(h.ray_chart ha ht).fderiv_eq]

theorem ray_pulled (ha : Attained (T i) (U i) j t a) :
    PlaneEquations.pulled (U i) (X (U i) j) (t,a) = PlaneEquations.pulled W (X W j) (t,a) := by
  change U i (graph (X (U i) j) (t,a)) = W (graph (X W j) (t,a))
  rw [← h.ray_event ha]
  exact h.field ha.below

theorem ray_wave (ha : Attained (T i) (U i) j t a) (ht : 0 < t) (k : Family) :
    PlaneEquations.wave (U i) k (graph (X (U i) j) (t,a)) =
      PlaneEquations.wave W k (graph (X W j) (t,a)) := by
  have hg : U i =ᶠ[𝓝 (graph (X (U i) j) (t,a))] W := h.field_germ ha.below ht
  unfold PlaneEquations.wave Interaction.component
  rw [← h.ray_event ha,hg.self_of_nhds,hg.fderiv_eq]

theorem ray_amplitude (ha : Attained (T i) (U i) j t a) (ht : 0 < t) :
    PlaneEquations.amplitude j (U i) (X (U i) j) (t,a) =
      PlaneEquations.amplitude j W (X W j) (t,a) := by
  unfold PlaneEquations.amplitude
  rw [h.ray_spacing ha ht,h.ray_wave ha ht j]

theorem ray_weak (ha : Attained (T i) (U i) j t a) (ht : 0 < t) (k : Family) :
    PlaneEquations.weak j (U i) (X (U i) j) k (t,a) = PlaneEquations.weak j W (X W j) k (t,a) := by
  unfold PlaneEquations.weak Interaction.others
  simp only [h.ray_wave ha ht k]

omit h in
private theorem positive_time {F : PlaneFlow.Scalar}
    (hl : ∀ᶠ t in 𝓝[<] τ, Below (T i) (graph F (t,a))) : 0 < τ := by
  obtain ⟨s,hs,hlt⟩ := (hl.and (show ∀ᶠ t in 𝓝[<] τ, t < τ from self_mem_nhdsWithin)).exists
  exact lt_of_le_of_lt hs.1 hlt

variable (ha : ∀ᶠ t in 𝓝[<] τ, Attained (T i) (U i) j t a)

/-- A singularity obstructs every extension of the common field along
the given physical curve. No label information is needed for this step. -/
theorem singular_germ {F : PlaneFlow.Scalar}
    (hl : ∀ᶠ t in 𝓝[<] τ, Below (T i) (graph F (t,a)))
    (hs : PlaneEndpoint.Singular (U i) F a τ x) :
    PlaneEndpoint.Singular W F a τ x := by
  refine ⟨hs.1,?_⟩
  rintro ⟨V,hV,he⟩
  apply hs.2
  refine ⟨V,hV,?_⟩
  filter_upwards [he,hl,Ioo_mem_nhdsLT (positive_time hl)] with t hv ht ht'
  exact hv.trans (h.field_germ ht ht'.1).symm

/-- A regular interior point of the union cannot be a terminal singularity. -/
theorem boundary {F : PlaneFlow.Scalar}
    (hl : ∀ᶠ t in 𝓝[<] τ, Below (T i) (graph F (t,a)))
    (hs : PlaneEndpoint.Singular (U i) F a τ x) :
    T i x = τ ∧ unionTop T x = τ := by
  have ht := positive_time hl
  have hc := (slope_continuous (h.part i).slope).continuousAt (x := x)
  have hh : Tendsto (fun t => F (t,a)) (𝓝[<] τ) (𝓝 x) :=
    (continuous_snd.tendsto (τ,x)).comp hs.1
  have ht' : Tendsto id (𝓝[<] τ) (𝓝 τ) := nhdsWithin_le_nhds
  have htop : τ ≤ T i x :=
    le_of_tendsto_of_tendsto ht' (hc.tendsto.comp hh) (hl.mono fun _ h' => h'.2.le)
  have hle : unionTop T x ≤ τ := by
    apply le_of_not_gt
    intro hl'
    have hb : Below (unionTop T) (τ,x) := ⟨ht.le,hl'⟩
    apply (h.singular_germ hl hs).2
    exact ⟨W,((h.bg.smooth _ hb).self_of_nhds.of_le (by simp)),Eventually.of_forall fun _ =>
      EventuallyEq.rfl⟩
  exact ⟨le_antisymm ((le_unionTop T i x).trans hle) htop,
    le_antisymm hle (htop.trans (le_unionTop T i x))⟩

include ha

theorem singular (hs : PlaneEndpoint.Singular (U i) (X (U i) j) a τ x) :
    PlaneEndpoint.Singular W (X W j) a τ x := by
  have hg := h.singular_germ (F := X (U i) j) (ha.mono fun _ hy => hy.below) hs
  refine ⟨hg.1.congr' (ha.mono fun _ hy => h.ray_event hy),?_⟩
  rintro ⟨V,hV,he⟩
  apply hg.2
  refine ⟨V,hV,?_⟩
  filter_upwards [ha,he] with t hy h'
  rw [h.ray_event hy]
  exact h'

/-- The terminal state and all limiting wave amplitudes are unchanged. -/
theorem incoming (hi : PlaneRate.Incoming j (U i) (X (U i) j) 1 a τ u v w) :
    PlaneRate.Incoming j W (X W j) 1 a τ u v w := by
  have ht := positive_time (F := X (U i) j) (a := a) (τ := τ) (i := i) (T := T)
    (ha.mono fun _ hy => hy.below)
  have hr := ha.and (Ioo_mem_nhdsLT ht)
  refine ⟨hi.dom,?_,hi.value.congr' (ha.mono fun _ hy => h.ray_pulled hy),
    hi.vanishes.congr' ?_,hi.main.congr' ?_,fun k => (hi.weak_limit k).congr' ?_,hi.nonzero⟩
  · filter_upwards [hr,hi.live] with t h₁ h₂
    have hy := h.attained h₁.1
    exact ⟨hy.characteristic,h.bg.physical _ hy.below,(h.ray_spacing h₁.1 h₁.2.1) ▸ h₂.2.2⟩
  · exact hr.mono fun _ hy => h.ray_spacing hy.1 hy.2.1
  · exact hr.mono fun _ hy => h.ray_amplitude hy.1 hy.2.1
  · exact hr.mono fun _ hy => h.ray_weak hy.1 hy.2.1 k

end JoinedPlane
end MHDFourCusp.Regional
end

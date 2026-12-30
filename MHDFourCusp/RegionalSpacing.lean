import MHDFourCusp.ForeignSpacing
import MHDFourCusp.PlaneUniqueness

/-!
# Spacing on all regular truncations of the common earlier graph

The only family of fields indexed by amplitude is the short-time plane
solution. On later truncations we need only the equations and the datum.
Uniqueness on the common backward cones identifies the fields and charts
near the entry event, without assuming compatibility of extensions.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD MHD.Linearized
open PlaneRays (α X event Background Entrance)
open PlaneFlow (Below Point)
open scoped ContDiff

variable {F : ℝ → PlaneRays.Profile} {K : Set State} {T : ℝ → ℝ} {U : PlaneRays.Profile}
variable {T₀ ε τ A δ η γ D : ℝ} {i : Family} {z : Point}

def earlyField (F : ℝ → PlaneRays.Profile) (ε : ℝ) := Scaled.physical ε ∘ F ε
def earlyChart (F : ℝ → PlaneRays.Profile) (i : Family) (ε : ℝ) := X (earlyField F ε) i

/-- Regularity on a single fixed time interval. In the amplitude variable
the smooth extension here is for the normalized perturbation and its
genuine characteristic flow. -/
structure FixedTime (F : ℝ → PlaneRays.Profile) (T₀ : ℝ) : Prop where
  pos : 0 < T₀
  solution : ∀ᶠ ε in 𝓝 (0:ℝ),
    Background (fun _ => T₀) (earlyField F ε) 1 univ ∧
    Entry.Datum (fun _ => T₀) (earlyField F ε) ε
  field : ∀ y : Point, y.1 ∈ Ico 0 T₀ → ContDiffAt ℝ 3 (Function.uncurry F) (0,y)
  chart : ∀ i, ∀ q : Point, q.1 ∈ Ico 0 T₀ →
    ContDiffAt ℝ 3 (Function.uncurry (earlyChart F i)) (0,q)

theorem FixedTime.slab (h : FixedTime F T₀) (i : Family) :
    Scaled.Slab F (earlyChart F i) i T₀ := by
  apply Scaled.Slab.of_physical h.pos h.field (h.chart i)
  · filter_upwards [h.solution] with ε he a
    exact ⟨he.2.initial a,(he.1.initial i (a := a) h.pos).1⟩
  · filter_upwards [h.solution] with ε he z hz
    exact ⟨he.1.physical z ⟨hz.1.le,hz.2⟩,
      he.1.forward_characteristic i hz.1.le (fun _ => hz.2) z.2⟩

/-- The label is fixed by the solution below the target even if the
truncation is lower than the entry time elsewhere. -/
theorem common_entry
    (f : Background (fun _ => T₀) (earlyField F ε) 1 univ)
    (f₀ : Entry.Datum (fun _ => T₀) (earlyField F ε) ε)
    (h : Background T U 1 K) (d : Entry.Datum T U ε)
    (hz : Below T z) (hτ : 0 < τ) (h₀ : τ < T₀) (ht : τ ≤ z.1) (i : Family) :
    earlyField F ε =ᶠ[𝓝 (Interaction.graph (X U i) (τ,α U i z))] U ∧
    earlyChart F i ε =ᶠ[𝓝 (τ,α U i z)] X U i := by
  have hm (a) : U (0,a) = earlyField F ε (0,a) := (d.initial a).trans (f₀.initial a).symm
  have hs : τ ∈ Icc 0 z.1 := ⟨hτ.le,ht⟩
  have he := h.event_below i hz hs
  have hb : Below (fun _ => T₀) (event U i z τ) := ⟨hτ.le,h₀⟩
  have h₁ := h.field_germ f he hb hτ hm
  have h₂ := h.chart_germ f he hb hτ hm i
  rw [h.own_label i hz hs] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

/-- The spacing bound applies to all labels, even outside a principal
strip. The second assertion records the principal expansion. -/
structure Protected (U : PlaneRays.Profile) (z : Point) (τ A ε η γ D : ℝ) : Prop where
  spacing : ∀ i, γ * ε ≤ Bootstrap.J (X U) (α U) i z
  principal : τ ≤ z.1 → ∀ i, |α U i z| ≤ A →
    Linearized.LongTime.Expansion i U (X U i) (α U i z) z.1 ε D ∧
    z.1 ≤ (timingData i).time ε - η

open Family

def EarlierGraph (ε η w : ℝ) (roof : ℝ → ℝ) :=
  PlaneRoof.Graph (fun i => (timingData i).time ε - η)
    (fun i => (timingData i).position ε) (rightFast.τ / 2 / ε) (2 * leftFast.τ / ε)
    (w/ε) roof ∧ Cauchy.Admissible (fun x _ => roof x)

/-- The graph and constants are chosen before the regular truncation,
so no joint regularity is required of the later solutions. -/
theorem all_rays (h : FixedTime F T₀) (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : Entry.radius δ 3 < A)
    (hsep : A + 9 ≤ τ) (hearly : τ < T₀) (hη : 0 < η) :
    ∃ w γ D : ℝ, 0 < w ∧ 0 < γ ∧ 0 < D ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ roof : ℝ → ℝ, EarlierGraph ε η w roof ∧
        ∀ T U, Background T U 1 K → Entry.Datum T U ε →
        ∀ z, Below T z → z.1 ≤ roof z.2 → Protected U z τ A ε η γ D := by
  let L := 2 * leftFast.τ
  have hL : 0 ≤ L := (mul_pos two_pos leftFast.τ_pos).le
  have hτ := e.time_pos
  have hq : 1 ≤ A := (Entry.radius_one e.pos 3).trans ha.le
  have hm (i : Family) : firstLabel i ∈ Icc (-A) A := by
    apply abs_le.mp
    unfold firstLabel
    rw [abs_mul, abs_of_pos Bump.q_pos]
    have hi : |i.sign| = 1 := by rcases i.sign_cases with h₁|h₁ <;> simp [h₁]
    rw [hi,one_mul]
    exact Bump.q_lt_one.le.trans hq
  have hs (a : ℝ) (h₁ : a ∈ Icc (-A) A) : |a| + 9 ≤ τ :=
    (add_le_add (abs_le.mpr h₁) le_rfl).trans hsep
  obtain ⟨R,B,hB,hboot⟩ := regional hc ho e ha hL
  obtain ⟨w,g,D,hw,hg,hD,hroof⟩ := LongTime.before_graph h.slab isCompact_Icc
    (convex_Icc _ _) hm ⟨hτ.le,hearly⟩ hs hc ho hB L hη
  refine ⟨w,min g (1/4),D,hw,lt_min hg (by norm_num),hD,?_⟩
  filter_upwards [hboot,hroof,away hc ho e hB hL R,
    eventually_nhdsWithin_of_eventually_nhds h.solution,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε hboot' hroof' haway f hε hsmall
  obtain ⟨roof,hg',hadm,hp⟩ := hroof'
  refine ⟨roof,⟨hg',hadm⟩,?_⟩
  intro T U bg d z hz htop
  have hb := hboot' T U bg d
  have hl : z.1 - τ ≤ L/ε :=
    (sub_le_self _ hτ.le).trans (htop.trans (hg'.bounds z.2).2)
  have hp' (ht : τ ≤ z.1) (i) (hi : |α U i z| ≤ A) :
      LongTime.Expansion i U (X U i) (α U i z) z.1 ε D ∧
      z.1 ≤ (timingData i).time ε - η ∧ g*ε ≤ Bootstrap.J (X U) (α U) i z := by
    have q := hb.principal bg hτ.le hε hsmall.le hz ht hl hi
    have ha' : α U i z ∈ Icc (-A) A := abs_le.mp hi
    obtain ⟨hu,hx⟩ := common_entry f.1 f.2 bg d hz hτ hearly ht i
    have endx : X U i (z.1,α U i z) = z.2 := (bg.velocity i).at_end hz
    exact hp i _ _ _ _ ha' q hu hx _ (right_mem_Icc.mpr ht) (by rw [endx]; exact htop)
  refine ⟨?_,fun ht i hi => ⟨(hp' ht i hi).1,(hp' ht i hi).2.1⟩⟩
  intro i
  by_cases hh : z.1 ≤ τ ∨ A ≤ |α U i z|
  · exact (mul_le_of_le_one_right (le_min hg.le (by norm_num : (0:ℝ) ≤ 1/4)) hsmall.le).trans
      ((min_le_right _ _).trans (haway T U bg d hb z hz hl i hh))
  · push_neg at hh
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hε)).trans
      (hp' hh.1.le i hh.2.le).2.2

end MHDFourCusp.Regional
end

import MHDFourCusp.GraphPaste
import MHDFourCusp.RegularMixed

/-!
# Taking the union of regular developments

We keep a single representative for negative times so that the equation
at the initial slice follows from a genuine equality on a neighborhood.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open MHD PlaneRays PlaneFlow Set Filter Topology
open scoped ContDiff

variable {K : Set State} {ε B : ℝ} {T S R : ℝ → ℝ} {U V : PlaneRays.Profile} {z : Point}

/-- The entire closed graph lies inside a single regular solution. -/
def Reach (ε : ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ T U, Regular T U ε ∧ ∀ x, R x < T x

theorem Reach.down (h : Reach ε R) (hs : ∀ x, S x ≤ R x) : Reach ε S := by
  obtain ⟨T,U,h₁,h₂⟩ := h
  exact ⟨T,U,h₁,fun x => (hs x).trans_lt (h₂ x)⟩

theorem Reach.cap (h : Reach ε R) (hb : 0 < B) (hu : ∀ x, R x < B) :
    ∃ T U, Regular T U ε ∧ (∀ x, T x ≤ B) ∧ ∀ x, R x < T x := by
  obtain ⟨T,U,h₁,h₂⟩ := h
  exact ⟨_,U,h₁.cap hb,fun _ => min_le_right _ _,fun x => lt_min (h₂ x) (hu x)⟩

theorem start : ∀ᶠ ε in 𝓝[>] (0:ℝ), Reach ε (fun _ => 1) := by
  obtain ⟨F,h⟩ := fixed_time (show (0:ℝ) < 2 by norm_num)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h.solution] with ε he
  exact ⟨_,_,⟨he.1.slope,he.2,he.1.physical,he.1.smooth⟩,fun _ => one_lt_two⟩

def Live (ε : ℝ) (K : Set State) (z : Point) (u : State) : Prop :=
  ∃ T U, Regular T U ε ∧ Background T U 1 K ∧ Below T z ∧ U z = u

theorem Live.unique {u v : State} (h : Live ε K z u) (g : Live ε K z v) : u = v := by
  obtain ⟨_,_,hu,h₁,hz,rfl⟩ := h
  obtain ⟨_,_,hv,h₂,hz',rfl⟩ := g
  exact h₁.agree h₂ hz hz' fun x _ => (hu.datum.initial x).trans (hv.datum.initial x).symm

open Classical in
def united (ε : ℝ) (K : Set State) (V : PlaneRays.Profile) (z : Point) : State :=
  if h : ∃ u, Live ε K z u then h.choose else V z

theorem Live.united_eq {u : State} (h : Live ε K z u) (V : PlaneRays.Profile) :
    united ε K V z = u := by
  unfold united
  exact (dif_pos (show ∃ u, Live ε K z u from ⟨u,h⟩)).trans
    (Live.unique (Exists.choose_spec (show ∃ u, Live ε K z u from ⟨u,h⟩)) h)

theorem united_germ (h : Regular T U ε) (bg : Background T U 1 K)
    (hz : Below T z) (ht : 0 < z.1 ∨ U = V) :
    united ε K V =ᶠ[𝓝 z] U := by
  have hc := (slope_continuous h.slope).comp (@continuous_snd ℝ ℝ _ _)
  have hh : ∀ᶠ y : Point in 𝓝 z, 0 ≤ y.1 ∨ U = V := by
    rcases ht with ht|he
    · exact (continuousAt_fst.tendsto.eventually (lt_mem_nhds ht)).mono fun _ hy =>
        Or.inl (le_of_lt hy)
    · exact Eventually.of_forall fun _ => Or.inr he
  filter_upwards [continuousAt_fst.eventually_lt hc.continuousAt hz.2,hh] with y hy hcase
  by_cases hl : 0 ≤ y.1
  · exact Live.united_eq (show Live ε K y (U y) from ⟨T,U,h,bg,⟨hl,hy⟩,rfl⟩) V
  have hn : ¬ ∃ u, Live ε K y u := by
    rintro ⟨_,_,_,_,_,h₁,_⟩
    exact hl h₁.1
  rw [united,dif_neg hn,hcase.resolve_left hl]

/-- Existence at each interior event and uniqueness give a solution on
the union without a compactness argument at the terminal time. -/
theorem regular_union (hs : Slope R) (hp : ∀ x, 0 < R x)
    (cover : ∀ z, Below R z → ∃ u, Live ε K z u) :
    ∃ W, Regular R W ε := by
  obtain ⟨_,T,V,h,bg,_,_⟩ := cover (0,0) ⟨le_rfl,hp 0⟩
  let W := united ε K V
  have at_zero (x : ℝ) : W =ᶠ[𝓝 (0,x)] V :=
    united_germ h bg (h.datum.below x) (Or.inr rfl)
  have local_eq (z : Point) (hz : Below R z) :
      ∃ S U, Regular S U ε ∧ Below S z ∧ W =ᶠ[𝓝 z] U := by
    rcases hz.1.eq_or_lt with he|ht
    · have he' : z = (0,z.2) := Prod.ext he.symm rfl
      rw [he']
      exact ⟨T,V,h,h.datum.below _,at_zero _⟩
    obtain ⟨_,S,U,hu,bgu,hy,_⟩ := cover z hz
    exact ⟨S,U,hu,hy,united_germ hu bgu hy (Or.inl ht)⟩
  refine ⟨W,hs,⟨hp,fun x => (at_zero x).self_of_nhds.trans (h.datum.initial x)⟩,?_,?_⟩
  · intro z hz
    obtain ⟨_,_,hu,hy,he⟩ := local_eq z hz
    exact MHD.FixedTime.transfer (hu.physical z hy) he
  · intro z hz
    obtain ⟨_,_,hu,hy,he⟩ := local_eq z hz
    filter_upwards [hu.smooth z hy,he.eventuallyEq_nhds] with y h₁ h₂
    exact h₁.congr_of_eventuallyEq h₂

end MHDFourCusp.Regional
end

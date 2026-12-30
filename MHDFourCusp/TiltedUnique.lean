import MHDFourCusp.TiltedRestart

/-!
# Forward uniqueness and gluing on a longitudinal graph

Translate both fields by the same graph height and attach the same frozen
slope to each. A compact range in the hyperbolic domain supplies a common
propagation speed on the unbounded cylinder. The derivative bound used for
uniqueness is local to each finite box.

The two solutions agree throughout the forward overlap. A switch anywhere
strictly inside it therefore gives a global smooth periodic representative.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphStep
open Cusp FullShear PressureEnergy CartesianEnergy Set Filter Topology
open Cauchy.Native (period pos)
open Divergence (Field SolvesAt)
open scoped ContDiff

def band (R : ℝ → ℝ) (δ : ℝ) : Set Point :=
  {z | clock z - R (axis z) ∈ Icc 0 δ}

def SameTrace (R : ℝ → ℝ) (U V : Field) : Prop :=
  ∀ x : Space, U (event (R (x 0)) x) = V (event (R (x 0)) x)

structure OnBand (R : ℝ → ℝ) (δ : ℝ) (J : Set Aux) (U : Field) : Prop where
  smooth : ContDiff ℝ ∞ U
  periods : periodic U
  values : ∀ z ∈ band R δ, Aug.pair (U z) (deriv R (axis z)) ∈ J
  equation : ∀ z ∈ band R δ, SolvesAt U z

variable {R : ℝ → ℝ} {δ : ℝ} {U V : Field} {z : Point}
  {J J' : Set Aux} {K K' : Set State}

theorem shift_band (R : ℝ → ℝ) (δ : ℝ) (z : Point) :
    shift R z ∈ band R δ ↔ clock z ∈ Icc 0 δ := by
  simp [band]

theorem OnBand.mono (a : OnBand R δ J U) (h : J ⊆ J') : OnBand R δ J' U :=
  ⟨a.smooth,a.periods,fun z hz => h (a.values z hz),a.equation⟩

theorem OnBand.of_physical (hU : ContDiff ℝ ∞ U) (pU : periodic U)
    (hs : ∀ x, |deriv R x| ≤ 1/2) (hk : MapsTo U (band R δ) K)
    (he : ∀ z ∈ band R δ, SolvesAt U z) : OnBand R δ (box K) U :=
  ⟨hU,pU,fun z hz => ⟨hk hz, hs (axis z)⟩,he⟩

theorem Solution.band {g : Datum} {r : ℝ}
    (h : Solution K r R g U) (hs : ∀ x, |deriv R x| ≤ 1/2) (hd : δ < r) :
    OnBand R δ (box K) U := by
  have ht (y) (hy : y ∈ GraphStep.band R δ) : |clock y - R (axis y)| < r := by
    rw [abs_of_nonneg hy.1]
    exact hy.2.trans_lt hd
  exact OnBand.of_physical h.smooth h.periods hs (fun _ hy => h.values _ (ht _ hy).le)
    (fun _ hy => h.equation _ (ht _ hy))

theorem OnBand.slab (a : OnBand R δ J U) (hR : ContDiff ℝ ∞ R) (hJ : J ⊆ domain) :
    Cartesian.ClassicalSlab period op trans J 0 δ (encode R U) := by
  have vals (z) (hz : Cartesian.time 2 z ∈ Icc 0 δ) : encode R U z ∈ J := by
    have h := a.values _ ((shift_band R δ z).mpr hz)
    rw [shift_axis] at h
    exact h
  have reg (z) : ContDiffAt ℝ 1 (encode R U) z :=
    (encode_smooth hR a.smooth.contDiffAt).of_le (by decide)
  refine ⟨encode_periodic R a.periods,vals,
    fun z _ => (reg z).continuousAt.continuousWithinAt,?_,?_⟩
  · intro z hz
    have ht := Ioc_subset_Icc_self hz
    exact ⟨reg z,encode_solves hR a.smooth.contDiffAt (hJ (vals z ht))
      (a.equation _ ((shift_band R δ z).mpr ht))⟩
  · intro b _
    obtain ⟨L,hL,bound⟩ := Cartesian.slab_gradient_bound period b 0 δ (encode R U)
      (fun z _ => reg z)
    exact ⟨L,hL,fun t ht x hx i => bound t (Ioc_subset_Icc_self ht) x hx (some i)⟩

theorem SameTrace.encoded (a : SameTrace R U V) (z : Point) (hz : Cartesian.time 2 z = 0) :
    encode R U z = encode R V z := by
  have eq := event_of_point z
  change clock z = 0 at hz
  rw [hz] at eq
  rw [← eq,encode,encode,shift_event,zero_add,a _]

theorem forward_unique (hR : ContDiff ℝ ∞ R) (hj : IsCompact J) (hs : J ⊆ domain)
    (u : OnBand R δ J U) (v : OnBand R δ J V) (h : SameTrace R U V) :
    EqOn U V (band R δ) := by
  have agree := Cartesian.slab_unique zero_lt_one pos symmetric hj hs (u.slab hR hs)
    (v.slab hR hs) h.encoded
  intro z hz
  have ht : Cartesian.time 2 (shift (-R) z) ∈ Icc 0 δ := by
    change clock (shift (-R) z) ∈ _
    rw [shift_clock,Pi.neg_apply,← sub_eq_add_neg]
    exact hz
  have eq := congrArg (Aug.physical (E := State) (W := ℝ)) (agree _ ht)
  simpa only [encode,Aug.physical_pair,neg_shift] using eq

theorem forward_unique_physical (hR : ContDiff ℝ ∞ R)
    (hk : IsCompact K) (safe : Safe K) (hk' : IsCompact K') (safe' : Safe K')
    (u : OnBand R δ (box K) U) (v : OnBand R δ (box K') V) (h : SameTrace R U V) :
    EqOn U V (band R δ) := by
  have hK := (box_sub safe (Subset.refl K)).trans (inter_subset_left)
  have hK' := (box_sub safe' (Subset.refl K')).trans (inter_subset_left)
  exact forward_unique hR ((box_compact hk).union (box_compact hk')) (union_subset hK hK')
    (u.mono subset_union_left) (v.mono subset_union_right) h

/-- The switching graph lies strictly inside the overlap. -/
def paste (R : ℝ → ℝ) (δ : ℝ) (U V : Field) (z : Point) :=
  if clock z ≤ R (axis z) + δ/2 then U z else V z

theorem paste_left (hd : 0 < δ) (h : EqOn U V (band R δ))
    (hz : clock z ≤ R (axis z) + δ) : paste R δ U V z = U z := by
  unfold paste
  split
  · rfl
  · exact (h (show z ∈ band R δ from ⟨by linarith,by linarith⟩)).symm

theorem paste_right (hd : 0 < δ) (h : EqOn U V (band R δ))
    (hz : R (axis z) ≤ clock z) : paste R δ U V z = V z := by
  unfold paste
  split
  · exact h (show z ∈ band R δ from ⟨by linarith,by linarith⟩)
  · rfl

theorem paste_left_germ (hR : Continuous R) (hd : 0 < δ) (h : EqOn U V (band R δ))
    (hz : clock z < R (axis z) + δ) : paste R δ U V =ᶠ[𝓝 z] U := by
  filter_upwards [(isOpen_lt clock.continuous
    ((hR.comp axis.continuous).add continuous_const)).eventually_mem hz] with y hy
  exact paste_left hd h (le_of_lt hy)

theorem paste_right_germ (hR : Continuous R) (hd : 0 < δ) (h : EqOn U V (band R δ))
    (hz : R (axis z) < clock z) : paste R δ U V =ᶠ[𝓝 z] V := by
  filter_upwards [(isOpen_lt (hR.comp axis.continuous) clock.continuous).eventually_mem hz]
    with y hy
  exact paste_right hd h (le_of_lt hy)

theorem paste_smooth (hR : Continuous R) (hd : 0 < δ) (h : EqOn U V (band R δ))
    (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (paste R δ U V) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : clock z < R (axis z) + δ
  · exact hu.contDiffAt.congr_of_eventuallyEq (paste_left_germ hR hd h hz)
  · exact hv.contDiffAt.congr_of_eventuallyEq (paste_right_germ hR hd h (by linarith))

theorem paste_periodic (R : ℝ → ℝ) (δ : ℝ) (hu : periodic U) (hv : periodic V) :
    periodic (paste R δ U V) := by
  intro i z
  simp only [paste,map_add,map_smul,axis_y,clock_y,smul_zero,add_zero,hu i z,hv i z]

theorem glue (hR : ContDiff ℝ ∞ R) (hd : 0 < δ) (hj : IsCompact J) (hs : J ⊆ domain)
    (u : OnBand R δ J U) (v : OnBand R δ J V) (h : SameTrace R U V) :
    ∃ F : Field, ContDiff ℝ ∞ F ∧ periodic F ∧
      (∀ z, clock z ≤ R (axis z) + δ → F z = U z) ∧ (∀ z, R (axis z) ≤ clock z → F z = V z) := by
  have he := forward_unique hR hj hs u v h
  exact ⟨paste R δ U V,paste_smooth hR.continuous hd he u.smooth v.smooth,
    paste_periodic _ _ u.periods v.periods,fun _ => paste_left hd he,fun _ => paste_right hd he⟩

end MHDFourCusp.MHD.GraphStep

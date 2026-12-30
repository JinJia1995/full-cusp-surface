import MHDFourCusp.PlaneTheorem
import MHDFourCusp.LabelBarrier

/-!
# A terminal rectangle at a fixed amplitude

Only the zeroth order bound and a speed gap will be used to obtain
higher regularity. We set both scale factors in the auxiliary strip
estimates equal to one. The actual Cauchy amplitude is unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations PlaneRays Regional Set Filter Topology
open scoped ContDiff

def interval (b r : ℝ) := Icc (b-r) (b+r)
def region (l t b r : ℝ) := Ico l t ×ˢ interval b r

def waveJet (i : Family) (U : Field) (j : Family) (m : ℕ) :=
  Commuted.T m (weak i U (X U i) j)

structure Band (i : Family) (U : Field) (K : Set State) (l t b r : ℝ) : Prop where
  start : l < t
  width : 0 < r
  compact : IsCompact K
  oblique : K ⊆ MHD.oblique
  live : ∀ q ∈ region l t b r, SolutionAt 1 U (Interaction.graph (X U i) q)
  smooth : ∀ q ∈ region l t b r, ∀ᶠ z in 𝓝 (Interaction.graph (X U i) q), ContDiffAt ℝ ∞ U z
  state : ∀ q ∈ region l t b r, pulled U (X U i) q ∈ K
  ray : ∀ q ∈ region l t b r, CharacteristicAt i U (X U i) q
  chart : ∀ q ∈ region l t b r, Mixed.Local (X U i) q
  positive : ∀ q ∈ region l t b r, 0 < Interaction.spacing (X U i) q
  base : ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ region l t b r,
    WeakEstimate.RawStrip i U (X U i) q 0 1 B 1

variable {i j : Family} {U : Field} {K : Set State} {l t b r : ℝ} {q : Point}

theorem raw_iff {N : ℕ} {B : ℝ} :
    WeakEstimate.RawStrip i U (X U i) q N 1 B 1 ↔
    |Interaction.spacing (X U i) q| ≤ B ∧ |amplitude i U (X U i) q| ≤ B ∧
    ∀ j, j ≠ i → ∀ m ≤ N, |waveJet i U j m q| ≤ B := by
  have eqn (j) (hj : j ≠ i) (m) : waveJet i U j m =
      Wall.chartTime (Wall.w Wall.mhd j U ∘ Interaction.graph (X U i)) m := by
    rw [WeakEstimate.chart_time,waveJet,weak_eq hj]
    rfl
  constructor
  · intro h
    refine ⟨h.J0,by simpa using h.v0,?_⟩
    intro j hj m hm
    rw [eqn j hj m]
    simpa using h.W0 j hj m hm
  · rintro ⟨hj,hv,hw⟩
    refine ⟨hj,by simpa using hv,?_⟩
    intro j hj m hm
    rw [← eqn j hj m]
    simpa using hw j hj m hm

namespace Band
variable (h : Band i U K l t b r)
include h

theorem strip {N : ℕ} {B : ℝ} (hq : q ∈ region l t b r)
    (hw : WeakEstimate.RawStrip i U (X U i) q N 1 B 1) :
    Nonempty (PureTime.Input K N B) :=
  ⟨hw.input zero_le_one le_rfl le_rfl (h.live q hq) (h.ray q hq)
    (h.smooth _ hq).self_of_nhds (h.chart q hq).here (h.state q hq)⟩

theorem smooth_wave (hq : q ∈ region l t b r) (j : Family) (m : ℕ) :
    ContDiffAt ℝ ∞ (waveJet i U j m) q := by
  apply Commuted.T_smooth
  by_cases hj : j = i
  · subst j
    rw [weak_self]
    exact contDiffAt_const
  exact ((h.ray q hq).transport (h.live q hq) hj (h.smooth q hq).self_of_nhds
    (h.chart q hq).here).smoothW

theorem gap_min :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : {j : Family // j ≠ i}, ∃ σ : ℝ, |σ| = 1 ∧
      ∀ q ∈ region l t b r, δ ≤ σ * gap i j U (X U i) q := by
  let I := {j : Family // j ≠ i}
  have hn : Nonempty I := by
    by_cases he : i = .leftFast
    · exact ⟨⟨.rightFast,by rw [he]; decide⟩⟩
    · exact ⟨⟨.leftFast,Ne.symm he⟩⟩
  have ne : K.Nonempty := ⟨_,h.state (l,b)
    ⟨left_mem_Ico.mpr h.start,⟨sub_le_self _ h.width.le,le_add_of_nonneg_right h.width.le⟩⟩⟩
  have has (j : I) : ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ region l t b r, δ ≤ |gap i j U (X U i) q| := by
    let f := fun u => |eigenvalue j u - eigenvalue i u|
    have hc : ContinuousOn f K := fun u hu =>
      (((eigenvalue_smooth j (h.oblique hu)).continuousAt.sub
        (eigenvalue_smooth i (h.oblique hu)).continuousAt).abs).continuousWithinAt
    obtain ⟨u,hu,hmin⟩ := h.compact.exists_isMinOn ne hc
    exact ⟨f u,abs_pos.mpr (sub_ne_zero.mpr (fun he =>
      j.2 (eigenvalue_injective (h.oblique hu) he))),fun q hq => hmin (h.state q hq)⟩
  choose d hd hh using has
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
  refine ⟨d j,hd j,?_⟩
  intro k
  apply LabelBarrier.orientation (hd j) _ (fun q hq =>
    (hj k (Finset.mem_univ k)).trans (hh k q hq))
  intro q hq
  have ho := h.oblique (h.state q hq)
  have hp : ContinuousAt (pulled U (X U i)) q :=
    (h.smooth q hq).self_of_nhds.continuousAt.comp
      (continuousAt_fst.prodMk (h.chart q hq).here.continuousAt)
  exact (((eigenvalue_smooth k ho).continuousAt.sub
    (eigenvalue_smooth i ho).continuousAt).comp hp).continuousWithinAt

end Band
end MHDFourCusp.Terminal
end

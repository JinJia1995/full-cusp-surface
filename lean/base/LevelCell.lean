import LevelInverse
import Localize

/-!
# The periodic inverse on an entire strip

Take the two endpoints of a physical interval on each fiber. A positive
slope and strict inequalities at the endpoints select one root. The
implicit function theorem gives a local smooth solution, and uniqueness
identifies it with the selected root at every nearby point. We extend
the resulting function by a cutoff in time and label only. In particular,
we never have to patch two different transverse representatives.
-/
namespace Cusp.FromGraph
open Set Filter Normal
open scoped ContDiff Topology
noncomputable section

variable {D E ι κ : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {a : κ} {l θ : D →L[ℝ] ℝ} {b : Symbols ι E}
  {U₀ : E} {u : D → E} {period : ι → D} {lo hi : D → ℝ}
  {B K : Set (ℝ × ℝ)}

theorem periodic_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ l : D →L[ℝ] ℝ) (hθ : ∀ i, θ (period i) = 0) (hl : ∀ i, l (period i) = 0)
    (hK : IsCompact K) (hB : IsOpen B) (hsub : K ⊆ B) {f : D → F}
    (smooth : ∀ x, (θ x,l x) ∈ B → ContDiffAt ℝ ∞ f x)
    (periodic : ∀ i x, (θ x,l x) ∈ B → f (x + period i) = f x) :
    ∃ g : D → F, ContDiff ℝ ∞ g ∧ (∀ i, Function.Periodic g (period i)) ∧
      ∀ x, (θ x,l x) ∈ K → g =ᶠ[𝓝 x] f := by
  obtain ⟨χ,hχ,hin,hout⟩ := Extension.compact_cutoff Localize.step_exists hK hB hsub
  let π := fun x => (θ x,l x)
  have hπ : ContDiff ℝ ∞ π := θ.contDiff.prodMk l.contDiff
  refine ⟨fun x => χ (π x) • f x,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro x
    by_cases h : π x ∈ B
    · exact (hχ.comp hπ).contDiffAt.smul (smooth x h)
    · apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
      filter_upwards [(hπ.continuous.tendsto x).eventually (hout _ h)] with y hy
      exact (congrArg (· • f y) hy).trans (zero_smul ℝ _)
  · intro i x
    have eq : π (x + period i) = π x := by simp [π,hθ i,hl i]
    dsimp only
    rw [eq]
    by_cases hx : π x ∈ B
    · rw [periodic i x hx]
    · have hz : χ (π x) = 0 := (hout _ hx).eq_of_nhds
      rw [hz,zero_smul,zero_smul]
  · intro x hx
    filter_upwards [(hπ.continuous.tendsto x).eventually (hin _ hx)] with y hy
    exact (congrArg (· • f y) hy).trans (one_smul ℝ _)

structure Bracket (e : κ → D) (a : κ) (θ l : D →L[ℝ] ℝ) (b : Symbols ι E)
    (U₀ : E) (u : D → E) (period : ι → D) (lo hi : D → ℝ) (B : Set (ℝ × ℝ)) : Prop where
  zone : IsOpen B
  clock : ∀ i, θ (period i) = 0
  label : ∀ i, l (period i) = 0
  left : Continuous lo
  right : Continuous hi
  left_period : ∀ i, Function.Periodic lo (period i)
  right_period : ∀ i, Function.Periodic hi (period i)
  smooth : ContDiff ℝ ∞ u
  periodic : ∀ i, Function.Periodic u (period i)
  bounds : ∀ x, (θ x,l x) ∈ B → lo x ≤ hi x ∧
    branchLabel e a l b U₀ u x (lo x) < l x ∧ l x < branchLabel e a l b U₀ u x (hi x)
  slope : ∀ x, (θ x,l x) ∈ B → ∀ r ∈ Icc (lo x) (hi x), 0 < branchSlope e a l b u x r

variable (h : Bracket e a θ l b U₀ u period lo hi B)
include h

theorem Bracket.root (x : D) (hx : (θ x,l x) ∈ B) :
    ∃ r, InnerRoot (branchLabel e a l b U₀ u x) (lo x) (hi x) (l x) r := by
  obtain ⟨ord,left,right⟩ := h.bounds x hx
  exact branch_root ord (fun s _ => branch_deriv h.smooth x s) (h.slope x hx) left right

theorem Bracket.translate (i : ι) (x : D) (s : ℝ) :
    branchLabel e a l b U₀ u (x+period i) s = branchLabel e a l b U₀ u x s := by
  unfold branchLabel
  rw [map_add,h.label i,add_zero,add_right_comm x (period i),h.periodic i]

theorem Bracket.select [CompleteSpace D] (hK : IsCompact K) (sub : K ⊆ B) :
    ∃ Φ : D → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ i, Function.Periodic Φ (period i)) ∧
      ∀ x, (θ x,l x) ∈ K → ∀ᶠ z in 𝓝 x,
        InnerRoot (branchLabel e a l b U₀ u z) (lo z) (hi z) (l z) (Φ z) := by
  classical
  have ex (x : D) : ∃ s : ℝ, (θ x,l x) ∈ B →
      InnerRoot (branchLabel e a l b U₀ u x) (lo x) (hi x) (l x) s := by
    by_cases hx : (θ x,l x) ∈ B
    · obtain ⟨s,hs⟩ := h.root x hx
      exact ⟨s,fun _ => hs⟩
    · exact ⟨0,fun h' => (hx h').elim⟩
  choose g hg using ex
  have near (x) (hx : (θ x,l x) ∈ B) : ∀ᶠ z in 𝓝 x, (θ z,l z) ∈ B :=
    (θ.continuous.prodMk l.continuous).continuousAt.eventually (h.zone.mem_nhds hx)
  have sm (x) (hx : (θ x,l x) ∈ B) : ContDiffAt ℝ ∞ g x := by
    have p := hg x hx
    obtain ⟨φ,hs,he,root⟩ := level_inverse h.smooth p.2.1
      (h.slope x hx (g x) (Ioo_subset_Icc_self p.1))
    have le : lo x < φ x := he.symm ▸ p.1.1
    have ri : φ x < hi x := he.symm ▸ p.1.2
    apply hs.congr_of_eventuallyEq
    filter_upwards [near x hx,root,
      (h.left.continuousAt.eventually_lt hs.continuousAt le),
      (hs.continuousAt.eventually_lt h.right.continuousAt ri)] with z hz eq h₁ h₂
    exact ((hg z hz).2.2 _ ⟨h₁.le,h₂.le⟩ eq).symm
  have per (i) (x) (hx : (θ x,l x) ∈ B) : g (x + period i) = g x := by
    have hx' : (θ (x+period i),l (x+period i)) ∈ B := by simp [h.clock i,h.label i,hx]
    obtain ⟨inner,eq,_⟩ := hg (x+period i) hx'
    rw [h.left_period i,h.right_period i] at inner
    rw [h.translate,map_add,h.label i,add_zero] at eq
    exact (hg x hx).2.2 _ (Ioo_subset_Icc_self inner) eq
  obtain ⟨Φ,hΦ,hper,same⟩ := periodic_extension θ l h.clock h.label hK h.zone sub sm per
  refine ⟨Φ,hΦ,hper,?_⟩
  intro x hx
  filter_upwards [same x hx,near x (sub hx)] with z hz hb
  rw [hz]
  exact hg z hb

end
end Cusp.FromGraph

import JoinField
import SmoothResult

/-!
# Spatial norms of traces on the cylinder

Each spatial direction is tangent to the physical time slice. For
representatives smooth at its points we can differentiate their common
trace along the corresponding lines, once for each letter of a word.
If the representatives agree on neighborhoods, locality of the
derivative gives the same conclusion without a regularity hypothesis.
-/
namespace Cusp.StripNorm
open Set Filter MeasureTheory Chain Entry Weights SimpleWave Strip FromGraph
open scoped ContDiff Topology

variable {ι κ E : Type} {D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R v : ℝ}
  {ax : Axes e t a y θ l lo up R} {m : Measure (ℝ × Icc lo up)}

theorem slice_trace_words (ax : Axes e t a y θ l lo up R) {U W : D → E}
    (same : ∀ x, θ x = v → W x = U x)
    (su : ∀ x, θ x = v → ContDiffAt ℝ ∞ U x)
    (sw : ∀ x, θ x = v → ContDiffAt ℝ ∞ W x)
    (α : List κ) (ht : t ∉ α) (x : D) (hx : θ x = v) :
    mixed e α W x = mixed e α U x := by
  induction α generalizing U W with
  | nil => exact same x hx
  | cons i α ih =>
    have hi : i ≠ t := fun eq => ht (List.mem_cons.mpr (Or.inl eq.symm))
    have tail : t ∉ α := fun h => ht (List.mem_cons.mpr (Or.inr h))
    have horizontal : θ (e i) = 0 := by
      rcases ax.dirs i hi with rfl | ⟨j,rfl⟩
      · exact ax.frame.1
      · exact ax.frame.2.2.1 j
    rw [mixed_cons,mixed_cons]
    refine ih ?_ (fun z hz => dir_smooth e i (su z hz)) (fun z hz => dir_smooth e i (sw z hz)) tail
    intro z hz
    have eq : W ∘ line z (e i) = U ∘ line z (e i) := by
      funext r
      exact same _ (by simp [line,map_smul,horizontal,hz])
    have dw := along e i ((sw z hz).differentiableAt (by simp))
    have du := along e i ((su z hz).differentiableAt (by simp))
    rw [eq] at dw
    exact dw.unique du

variable [Fintype κ] [DecidableEq κ]

def SliceCauchy (ax : Axes e t a y θ l lo up R) (m : Measure (ℝ × Icc lo up))
    (W : ℕ → D → E) (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
    Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) (W i) (W j) (ax.cylinder v z)) m ∧
    (∫ z, spatialDensity e t (2*sob (n+1)+1) (W i) (W j) (ax.cylinder v z) ∂m) ≤ ε

namespace SliceCauchy

variable {f W : ℕ → D → E}

theorem subseq (initial : SliceCauchy ax m f v) {φ : ℕ → ℕ} (mono : StrictMono φ) :
    SliceCauchy ax m (f ∘ φ) v := by
  intro ε he
  obtain ⟨N,tail⟩ := initial ε he
  exact ⟨N,fun i hi j hj => tail (φ i) (hi.trans (mono.id_le i))
    (φ j) (hj.trans (mono.id_le j))⟩

theorem of_words (initial : SliceCauchy ax m f v)
    (eq : ∀ i α, t ∉ α → ∀ x, θ x = v → mixed e α (W i) x = mixed e α (f i) x) :
    SliceCauchy ax m W v := by
  intro ε he
  obtain ⟨N,tail⟩ := initial ε he
  refine ⟨N,?_⟩
  intro i hi j hj
  have density (z : ℝ × Icc lo up) :
      spatialDensity e t (2*sob (n+1)+1) (W i) (W j) (ax.cylinder v z) =
      spatialDensity e t (2*sob (n+1)+1) (f i) (f j) (ax.cylinder v z) := by
    refine Finset.sum_congr rfl ?_
    intro α ha
    have ht := (Cell.mem_spatialWords.mp ha).2
    have time := (ax.cylinder_coord v z).1
    rw [eq i α ht _ time,eq j α ht _ time]
  simp only [density]
  exact tail i hi j hj

theorem trace (initial : SliceCauchy ax m f v)
    (same : ∀ i x, θ x = v → W i x = f i x)
    (sf : ∀ i x, θ x = v → ContDiffAt ℝ ∞ (f i) x)
    (sw : ∀ i x, θ x = v → ContDiffAt ℝ ∞ (W i) x) :
    SliceCauchy ax m W v :=
  initial.of_words (fun i => slice_trace_words ax (same i) (sf i) (sw i))

theorem germ (initial : SliceCauchy ax m f v)
    (same : ∀ i x, θ x = v → W i =ᶠ[𝓝 x] f i) :
    SliceCauchy ax m W v :=
  initial.of_words (fun i α _ x hx => (Germ.mixed_eventuallyEq e α (same i x hx)).eq_of_nhds)

end SliceCauchy

namespace SliceBound

variable {base U W : D → E} {H H' : Set E} {B : ℝ}

theorem of_words (h : SliceBound ax m base H U v B)
    (eq : ∀ α, t ∉ α → ∀ x, θ x = v → mixed e α W x = mixed e α U x) :
    SliceBound ax m base H W v B := by
  have density (z : ℝ × Icc lo up) :
      spatialDensity e t (2*sob (n+1)+1) W base (ax.cylinder v z) =
      spatialDensity e t (2*sob (n+1)+1) U base (ax.cylinder v z) := by
    refine Finset.sum_congr rfl ?_
    intro α ha
    rw [eq α (Cell.mem_spatialWords.mp ha).2 _ (ax.cylinder_coord v z).1]
  constructor
  · intro z
    have same : W (ax.cylinder v z) = U (ax.cylinder v z) :=
      eq [] (by simp) _ (ax.cylinder_coord v z).1
    exact same.symm ▸ h.1 z
  · simp only [density]
    exact h.2

theorem congr (h : SliceBound ax m base H U v B)
    (same : ∀ x, θ x = v → W x = U x)
    (su : ∀ x, θ x = v → ContDiffAt ℝ ∞ U x)
    (sw : ∀ x, θ x = v → ContDiffAt ℝ ∞ W x) :
    SliceBound ax m base H W v B :=
  h.of_words (slice_trace_words ax same su sw)

theorem germ (h : SliceBound ax m base H U v B)
    (same : ∀ x, θ x = v → W =ᶠ[𝓝 x] U) :
    SliceBound ax m base H W v B :=
  h.of_words (fun α _ x hx => (Germ.mixed_eventuallyEq e α (same x hx)).eq_of_nhds)

theorem mono (h : SliceBound ax m base H U v B) (sub : H ⊆ H') :
    SliceBound ax m base H' U v B :=
  ⟨fun z => sub (h.1 z),h.2⟩

end SliceBound

end Cusp.StripNorm

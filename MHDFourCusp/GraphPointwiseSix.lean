import MHDFourCusp.GraphProductSix

/-!
# A homogeneous bound for every differentiated graph trace

The two inductions are separate. Graph differentiation first reduces
each trace derivative to physical mixed derivatives. Only then do we
eliminate the time letters by the equation. No derivative of the
height of order higher than the order of the trace is needed.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology
open Divergence (Field SolvesAt)
open PressureWord (step jet step_smooth jet_smooth terms)
open scoped ContDiff

variable {K : Set State} {B H L : ℝ} {n m a b : ℕ}

namespace Six

namespace GraphPoint
variable (p : GraphPoint K B H)

theorem dir_transverse (β : PressureWord.Word) (i : Fin 3) (hi : i ≠ 0) :
    dir i (p.trace β) = p.trace (β ++ [some i]) := by
  have hd (z) := (jet_smooth (p.smooth z) β).differentiableAt (by simp)
  have he : jet (β ++ [some i]) p.U = step (some i) (jet β p.U) :=
    Embedding.mixed_append Cartesian.e β [some i] p.U
  rw [trace,trace,he]
  exact restrictGraph_transverse_step (p.height.smooth.of_le (by decide)) hd i hi

theorem dir_long (β : PressureWord.Word) :
    dir 0 (p.trace β) = fun z => p.trace (β ++ [some 0]) z +
      p.scale 1 z • p.trace (β ++ [none]) z := by
  have he (i : PressureWord.Index) : jet (β ++ [i]) p.U = step i (jet β p.U) :=
    Embedding.mixed_append Cartesian.e β [i] p.U
  funext z
  simp only [trace,he,scale,iteratedDeriv_one]
  exact restrictGraph_longitudinal_step (p.height.smooth.of_le (by decide)) z
    ((jet_smooth (p.smooth z) β).differentiableAt (by simp))

end GraphPoint

/-- The induction stops once all spatial letters have been
transferred to the physical field. -/
theorem transfer (hK : IsCompact K) (ho : K ⊆ Ω) (B H : ℝ) (n : ℕ)
    (α : List (Fin 3)) (β : PressureWord.Word) (hn : α.length ≤ n)
    (ha : 1 ≤ α.length+β.length) (hb : α.length+β.length ≤ 6) :
    Bound α (fun p : GraphPoint K B H => p.trace β) := by
  induction n generalizing α β with
  | zero =>
    have he : α = [] := List.length_eq_zero_iff.mp (by omega)
    subst α
    simp only [List.length_nil,zero_add] at ha hb
    obtain ⟨C,hC,h⟩ := physical_word hK ho B ha hb
    exact ⟨C,hC,fun p => h p.U p.target p.data⟩
  | succ n ih =>
    cases α with
    | nil =>
      obtain ⟨C,hC,h⟩ := physical_word (α := β) hK ho B (by simpa using ha) (by simpa using hb)
      exact ⟨C,hC,fun p => h p.U p.target p.data⟩
    | cons i α =>
      rw [List.length_cons] at hn hb
      have hh := ih α (β ++ [some i]) (by omega) (by simp; omega) (by simp; omega)
      apply Bound.cons
      by_cases hi : i = 0
      · subst i
        have ht := Bound.product (α := α) (f := fun p : GraphPoint K B H => p.trace (β ++ [none]))
          1 le_rfl (by omega) (fun p => p.trace_smooth _) (fun γ hg =>
            ih γ _ (by omega) (by simp; omega) (by simp; omega))
        exact (hh.add ht (fun p => p.trace_smooth _)
          (fun p => (p.scale_smooth 1).smul (p.trace_smooth _))).congr fun p => (p.dir_long β).symm
      · exact hh.congr fun p => (p.dir_transverse β i hi).symm

theorem one_word (hK : IsCompact K) (ho : K ⊆ Ω) (B H : ℝ)
    (α : List (Fin 3)) (ha : 1 ≤ α.length) (hb : α.length ≤ 6) :
    Bound α (fun p : GraphPoint K B H => restrictGraph p.R p.s p.U) :=
  transfer hK ho B H _ α [] le_rfl ha hb

/-- Make the constant uniform in every word of order one to six. -/
theorem finite_words {P : List (Fin 3) → ℝ → Prop}
    (has : ∀ α, 1 ≤ α.length → α.length ≤ 6 → ∃ C, 0 ≤ C ∧ P α C)
    (mono : ∀ α C D, C ≤ D → P α C → P α D) :
    ∃ C, 0 < C ∧ ∀ α, 1 ≤ α.length → α.length ≤ 6 → P α C := by
  have hw (i : PositiveSix) : ∃ C, 0 ≤ C ∧ P (List.ofFn i.2) C :=
    has _ (by simp) (by rw [List.length_ofFn]; omega)
  choose c hc h using hw
  let D := 1 + ∑ i, c i
  have hd : 0 < D := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hc i)
  have hb (i : PositiveSix) : P (List.ofFn i.2) D :=
    mono _ _ _ ((Finset.single_le_sum (f := c) (fun j _ => hc j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)) (h i)
  have hβ (k : ℕ) (hk : 1 ≤ k) (hm : k ≤ 6) (β : Word k) : P (List.ofFn β) D := by
    cases k with
    | zero => omega
    | succ n => exact hb ⟨⟨n,by omega⟩,β⟩
  exact ⟨D,hd,fun α ha hα => by simpa only [List.ofFn_get] using hβ α.length ha hα α.get⟩

theorem pointwise (hK : IsCompact K) (ho : K ⊆ Ω) (B H : ℝ) :
    ∃ C > (0:ℝ), ∀ α : List (Fin 3), 1 ≤ α.length → α.length ≤ 6 →
      ∀ p : GraphPoint K B H, ‖cylinderJet α (restrictGraph p.R p.s p.U) p.z‖ ≤
        C * spatialSix p.U p.target := by
  refine finite_words (fun α ha hb => one_word hK ho B H α ha hb) ?_
  intro α C D h hC p
  exact (hC p).trans (mul_le_mul_of_nonneg_right h p.nonneg)

/-- Conditions on the whole graph for the integral estimate. Physical
smoothness is needed along the graph. The PDE and low jets are required
only at the events over the integration cylinder. -/
structure Slice (K : Set State) (B H : ℝ) (R : ℝ → ℝ) (s : ℝ) (U : Field) : Prop where
  height : Height H R s
  smooth : ∀ y, ContDiffAt ℝ ∞ U (push R (event s y))
  solution : ∀ z ∈ cylinder, ∀ᶠ x in 𝓝 (push R (event s z)), SolvesAt U x
  state : ∀ z ∈ cylinder, U (push R (event s z)) ∈ K
  low : ∀ z ∈ cylinder, ∀ k, 1 ≤ k → k ≤ 3 → ∀ β : Word k,
    ‖spaceJet β U (push R (event s z))‖ ≤ B

variable {R : ℝ → ℝ} {s : ℝ} {U : Field}

def Slice.atPoint (h : Slice K B H R s U) (z : Space) (hz : z ∈ cylinder) :
    GraphPoint K B H :=
  ⟨R,s,z,U,h.height,h.smooth,⟨h.smooth z,h.solution z hz,h.state z hz,h.low z hz⟩⟩

theorem Slice.contDiff (h : Slice K B H R s U) (α : List (Fin 3)) :
    ContDiff ℝ ∞ (cylinderJet α (restrictGraph R s U)) :=
  Embedding.mixed_smooth _ _ (restrictGraph_smooth h.height.smooth h.smooth)

end Six

theorem graph_six_pointwise (hK : IsCompact K) (ho : K ⊆ Ω) (B H : ℝ) :
    ∃ C > (0:ℝ), ∀ {R s U}, Six.Slice K B H R s U →
      ∀ α : List (Fin 3), 1 ≤ α.length → α.length ≤ 6 → ∀ z ∈ cylinder,
        ‖cylinderJet α (restrictGraph R s U) z‖ ≤ C * spatialSix U (push R (event s z)) := by
  obtain ⟨C,hC,h⟩ := Six.pointwise hK ho B H
  exact ⟨C,hC,fun {_ _ _} hs α ha hb z hz => h α ha hb (hs.atPoint z hz)⟩

end MHDFourCusp.MHD.CartesianEnergy
end

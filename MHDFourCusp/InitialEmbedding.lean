import MHDFourCusp.GraphPointwise

/-!
# The initial Sobolev bound

The time derivative in the tilted derivative drops out at level
zero. Every term in the mixed embedding is then an initial spatial
word. The constant 64 comes from applying the fundamental theorem
of calculus once in each of the three spatial directions.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open Divergence (Field)
open scoped ContDiff

variable {N k : ℕ} {V W : Field} {R : ℝ → ℝ}

theorem initial_word (hR : ContDiff ℝ ∞ R)
    (hw : ∀ z, ContDiffAt ℝ ∞ W (push R (event 0 z)))
    (hk : k+3 ≤ N) (α : Word k) {l : List (Fin 3)} (hl : l.length ≤ 2)
    (h₀ : 0 ∉ l) {β : List (Fin 3)} (hb : β ∈ [l,l++[0]]) (z : Space) :
    ‖cylinderJet β (restrictGraph R 0 (spaceJet α W)) z‖^2 ≤
      squares R 0 (raw N W) z := by
  obtain ⟨γ,hg,he⟩ := cylinderJet_spaceJet hR hw α h₀
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h
  · rw [h,hg]
    exact raw_square (by omega : k+l.length ≤ N) γ W _
  · rw [h,he,zero_mul,zero_smul,add_zero,step_spaceJet]
    exact raw_square (by omega : k+l.length+1 ≤ N) _ W _

theorem initial_sup (hR : ContDiff ℝ ∞ R) (hp : periodic W)
    (hw : ∀ z ∈ cylinder, ContDiffAt ℝ ∞ W (push R (event 0 z)))
    (hi : IntegrableOn (squares R 0 (raw N W)) cylinder)
    (hk : k+3 ≤ N) (α : Word k) (z : Space) :
    ‖spaceJet α W (push R (event 0 z))‖^2 ≤ 64 * energy R 0 (raw N W) := by
  apply (hp.spaceJet α).uniform _ z
  have h := hp.smooth hw
  have hf := restrictGraph_spaceJet_smooth hR h α
  refine mixed_sobolev_eight (hf.of_le (by decide)) ?_
  intro l hl β hb
  have h₁ : l.length ≤ 2 ∧ 0 ∉ l := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> decide
  have hc := (((jet_cont hf β).continuous.norm).pow 2).continuousOn (s := cylinder)
  exact squeeze hc (fun _ _ => sq_nonneg _) hi (fun z _ =>
    initial_word hR h hk α h₁.1 h₁.2 hb z)

def datumDensity (N : ℕ) (f : Space → State) (z : Space) :=
  ∑ i : Orders N, ‖cylinderJet (List.ofFn i.2) f z‖^2

def datumEnergy (N : ℕ) (f : Space → State) := ∫ z in cylinder, datumDensity N f z

def initial (W : Field) (z : Space) := W (event 0 z)

theorem initial_zero (R : ℝ → ℝ) (W : Field) :
    restrictGraph R 0 W = initial W := by
  ext z
  simp only [restrictGraph,push_event,zero_mul,initial]

theorem initial_step (hR : ContDiff ℝ ∞ R)
    (hw : ∀ z, ContDiffAt ℝ ∞ W (push R (event 0 z))) (i : Fin 3) :
    Chain.directional spatialAxis i (restrictGraph R 0 W) =
      restrictGraph R 0 (PressureWord.step (some i) W) := by
  by_cases hi : i = 0
  · subst i
    funext z
    rw [restrictGraph_longitudinal_step (hR.of_le (by decide)) z
      ((hw z).differentiableAt (by simp)),zero_mul,zero_smul,add_zero]
    rfl
  exact restrictGraph_transverse_step (hR.of_le (by decide))
    (fun z => (hw z).differentiableAt (by simp)) i hi

theorem initial_jet (hR : ContDiff ℝ ∞ R)
    (hw : ∀ z, ContDiffAt ℝ ∞ W (push R (event 0 z))) (α : List (Fin 3)) :
    cylinderJet α (restrictGraph R 0 W) =
      restrictGraph R 0 (PressureWord.jet (α.map some) W) := by
  induction α generalizing W with
  | nil => rfl
  | cons i α ih =>
    rw [cylinderJet,Chain.mixed_cons,initial_step hR hw,List.map_cons,PressureWord.jet_cons]
    exact ih (fun z => PressureWord.step_smooth (hw z) _)

theorem initial_density (hR : ContDiff ℝ ∞ R) (hp : periodic W)
    (hw : ∀ z ∈ cylinder, ContDiffAt ℝ ∞ W (push R (event 0 z))) (N : ℕ) :
    squares R 0 (raw N W) = datumDensity N (initial W) := by
  rw [← initial_zero R]
  funext z
  unfold datumDensity squares squareSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [initial_jet hR (hp.smooth hw)]
  rfl

end MHDFourCusp.MHD.CartesianEnergy
end

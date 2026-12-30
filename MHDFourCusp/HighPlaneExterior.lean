import MHDFourCusp.HighPlaneScaledState

/-! Away from an exterior label with positive spacing, the original
longitudinal derivative is an ordinary uniformly priced derivative. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Chain Filter Set Topology
open MHD MHD.PlaneEquations MHD.Pressure Regional
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => Sample.incoming i ρ L B

def Exterior (j : ℝ) := {c : Σ₀ // j ≤ c.w.J c.v}

namespace PlaneJets
variable {I I' E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter I} {x : I → Point} {n : ℕ} {f : I → Point → E}

theorem reindex (h : PlaneJets l x n f) (g : I' → I) :
    PlaneJets (comap g l) (x ∘ g) n (f ∘ g) := by
  refine ⟨fun c => h.reg (g c),?_⟩
  intro α ha
  obtain ⟨C,hC,hB⟩ := h.bound α ha
  exact ⟨C,hC,(tendsto_comap.eventually hB)⟩
end PlaneJets

variable {j : ℝ}
local notation "Σₑ" => Exterior (i := i) (ρ := ρ) (L := L) (B := B) j
local notation "fₑ" => comap (Subtype.val : Σₑ → Σ₀) 𝓕
local notation "pₑ" => original ∘ (Subtype.val : Σₑ → Σ₀)

def oldInv (c : Σ₀) (z : Point) := (c.w.ch.position 1 0 z)⁻¹

theorem exterior_inv_jets (hj : 0 < j) (n : ℕ) :
    PlaneJets fₑ pₑ n (oldInv ∘ (Subtype.val : Σₑ → Σ₀)) := by
  have h := (spacing_jets (i := i) (ρ := ρ) (L := L) (B := B) n).reindex (Subtype.val : Σₑ → Σ₀)
  apply h.compact (G := fun x : ℝ => x⁻¹) (K := Icc (j/2) (3/2 * price i ρ)) isCompact_Icc
  · intro e
    have hμ := e.val.w.μ_bounds e.val.box
    have hJ := e.val.J_bounds
    have he : e.val.w.ch.position 1 0 (original e.val) = e.val.w.J e.val.v * e.val.w.μ (original e.val) := by
      unfold original Window.J
      exact (div_mul_cancel₀ _ (by linarith only [hμ.1])).symm
    change e.val.w.ch.position 1 0 (original e.val) ∈ _
    rw [he]
    constructor
    · exact (by linarith : j/2 = j*(1/2)).le.trans (mul_le_mul e.property hμ.1.le (by norm_num) hJ.1.le)
    · exact (mul_le_mul hJ.2 hμ.2.le (by linarith only [hμ.1]) (hJ.1.le.trans hJ.2)).trans_eq (mul_comm _ _)
  · intro z hz
    exact contDiffAt_id.inv (lt_of_lt_of_le (by positivity : 0 < j/2) hz.1).ne'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cartDx (c : Σ₀) (f : Point → E) (z : Point) := oldInv c z • Chain.directional axis true f z

def cartIter (c : Σ₀) (f : Point → E) : ℕ → Point → E
  | 0 => f
  | n+1 => cartDx c (cartIter c f n)

theorem exterior_cartDx {n : ℕ} (hj : 0 < j) {f : Σₑ → Point → E}
    (h : PlaneJets fₑ pₑ (n+1) f) :
    PlaneJets fₑ pₑ n (fun e => cartDx e.val (f e)) :=
  (exterior_inv_jets hj n).smul (h.dir true)

theorem exterior_cartIter (hj : 0 < j) (n : ℕ) {f : Σ₀ → Point → E}
    (h : PlaneJets 𝓕 original n f) :
    Uniform fₑ (fun e : Σₑ => cartIter e.val (f e.val) n (original e.val)) := by
  have h' : PlaneJets fₑ pₑ n (f ∘ (Subtype.val : Σₑ → Σ₀)) := h.reindex _
  have main : ∀ k m : ℕ, k+m ≤ n → PlaneJets fₑ pₑ m (fun e : Σₑ => cartIter e.val (f e.val) k) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      exact ⟨h'.reg,fun α ha => h'.bound α (ha.trans (by simpa using hm))⟩
    | succ k ih =>
      intro m hm
      exact exterior_cartDx hj (ih (m+1) (by omega))
  exact (main n 0 (by simp)).at_zero

theorem exterior_scaled_state (hj : 0 < j) (n : ℕ) :
    Uniform fₑ (fun e : Σₑ => cartIter e.val (scaledOldState e.val) n (original e.val)) :=
  exterior_cartIter hj n (scaled_state_jets n)

end MHDFourCusp.Terminal.EntranceCell.Dilation
end

#print axioms MHDFourCusp.Terminal.EntranceCell.Dilation.exterior_scaled_state

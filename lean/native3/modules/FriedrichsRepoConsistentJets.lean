import FriedrichsRepoSixJets
import FriedrichsSmoothRepresentative

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 1300000

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [ProperSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Glue the individually constructed finite-order jets by uniqueness
of the smooth representative of each L² slice. -/
theorem repo_actual_consistent_jets
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (hF : ∀ β, β ≠ [] → MemLp (cylinderJet ax β f) 2 volume)
    (hFb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β, β.length ≤ n → ∀ x, ‖cylinderJet ax β f x‖ ≤ C)
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j x, ‖A j x‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (U : ℝ → L2Cylinder p q E) {τ : ℝ} (hτ : 0 < τ)
    (hU : ∀ t ∈ Ioo (-τ) τ, HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t)
    (u₀ : Cylinder3 p q → E) (hu₀ : ContDiff ℝ ∞ (u₀ ∘ cover3))
    (h₀ : (⇑(U 0) : Cylinder3 p q → E) =ᵐ[volume] u₀)
    (hJ₀ : ∀ β, MemLp (cylinderJet ax β u₀) 2 volume) :
    ∃ u : ℝ → Cylinder3 p q → E, ∃ W : List (Fin 3) → ℝ → L2Cylinder p q E,
      u 0 = u₀ ∧ (∀ β, W β 0 = (hJ₀ β).toLp _) ∧
      ∀ t ∈ Ioo (-τ) τ, ContDiff ℝ ∞ (u t ∘ cover3) ∧
        (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] u t ∧
        ∀ β, (⇑(W β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β (u t) ∧
          ∃ hG : MemLp (cylinderJet ax β (repoTransportSource hr i f A (U t))) 2 volume,
            HasDerivAt (W β) (-repoKernelCLM hr i hp hq (hG.toLp _)) t := by
  classical
  let z := Ioo (-τ) τ
  have hz₀ : (0:ℝ) ∈ z := ⟨neg_lt_zero.mpr hτ,hτ⟩
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  have hh (m : ℕ) : ∃ Q : ℝ → L2Cylinder p q E, Q 0 = 0 ∧ ∀ t ∈ z,
      let u := fun x => u₀ x - coveredKernel k (Q t) x
      (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] u ∧
      ∀ β, β.length ≤ m+1 →
        let W := fun a => (hJ₀ β).toLp (cylinderJet ax β u₀) -
          repoMixedKernelCLM hr i hp hq β (Q a)
        ContDiff ℝ ∞ (u ∘ cover3) ∧
        (⇑(W t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u ∧
        ∃ hG : MemLp (cylinderJet ax β (repoTransportSource hr i f A (U t))) 2 volume,
          HasDerivAt W (-repoKernelCLM hr i hp hq (hG.toLp _)) t := by
    obtain ⟨M,_,hM⟩ := hFb (m+1)
    obtain ⟨Q,hQ₀,hQ⟩ := repoApproximateRhs_all_jets hr i hp hq f hf A K L hA hK b
      (m+1) (by omega) hfs hAs hb z isOpen_Ioo (convex_Ioo _ _) hz₀ U hU
      u₀ hu₀ h₀ (fun β _ => hJ₀ β) (fun β hn _ => hF β hn) M hM
    refine ⟨Q,hQ₀,fun t ht => ⟨(hQ t ht).1,fun β hβ => ?_⟩⟩
    have h := (hQ t ht).2 β hβ
    exact ⟨h.1,h.2.1,_,h.2.2⟩
  choose Q hQ₀ hQ using hh
  let rep (m : ℕ) (t : ℝ) (x : Cylinder3 p q) := u₀ x - coveredKernel k (Q m t) x
  let u := rep 0
  let W (β : List (Fin 3)) (t : ℝ) := (hJ₀ β).toLp (cylinderJet ax β u₀) -
    repoMixedKernelCLM hr i hp hq β (Q β.length t)
  have hr' (m : ℕ) (t : ℝ) (ht : t ∈ z) :
      (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] rep m t := (hQ m t ht).1
  have hsu (m : ℕ) (t : ℝ) (ht : t ∈ z) : ContDiff ℝ ∞ (rep m t ∘ cover3) :=
    ((hQ m t ht).2 [] (by simp)).1
  have hu (m : ℕ) (t : ℝ) (ht : t ∈ z) : rep m t = u t := eq_of_smooth_cylinder_ae _ _
    (hsu m t ht) (hsu 0 t ht) ((hr' m t ht).symm.trans (hr' 0 t ht))
  have hzero : u 0 = u₀ :=
    eq_of_smooth_cylinder_ae _ _ (hsu 0 0 hz₀) hu₀ ((hr' 0 0 hz₀).symm.trans h₀)
  refine ⟨u,W,hzero,fun β => by simp only [W,hQ₀,map_zero,sub_zero],fun t ht =>
    ⟨hsu 0 t ht,hr' 0 t ht,fun β => ?_⟩⟩
  have H := ((hQ β.length t ht).2 β (by omega)).2
  exact ⟨H.1.trans (Filter.EventuallyEq.of_eq (congrArg (cylinderJet ax β) (hu β.length t ht))),H.2⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_actual_consistent_jets

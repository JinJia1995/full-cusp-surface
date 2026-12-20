import FriedrichsRadiusLimitL2
import FriedrichsRepoCommonTime

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 1900
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [ProperSpace E]
  [SecondCountableTopology (E →L[ℝ] E)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

open Filter
open scoped Topology

/-- Genuine L² convergence at a linear radius rate, uniformly in time
on the common interval of the actual Friedrichs trajectories. -/
theorem repo_approximate_L2_limit
    (hr : 0 < r) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume) (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j z, ‖A j z‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B) (K₀ L₀ : ℝ≥0)
    (hK₀ : ∀ y, ‖B y‖ ≤ K₀) (hL₀ : LipschitzWith L₀ B)
    (B₀ : E →L[ℝ] E) (hsupp : HasCompactSupport (fun y => B y - B₀))
    {c : ℝ} (hc : 0 < c) (hCo : ∀ y v, c * ‖v‖^2 ≤ ⟪B y v,v⟫_ℝ)
    (hBS : ∀ y v w, ⟪B y v,w⟫_ℝ = ⟪v,B y w⟫_ℝ)
    (hBA : ∀ j y v w, ⟪(B y).comp (A j y) v,w⟫_ℝ = ⟪v,(B y).comp (A j y) w⟫_ℝ)
    (hF : ∀ β, β ≠ [] → β.length ≤ 7 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hBf : 0 ≤ Bf) (hFb : ∀ β, β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf)
    (u₀ : Cylinder3 p q → E) (hu₀ : ContDiff ℝ ∞ (u₀ ∘ cover3))
    (hJ₀ : ∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α u₀) 2 volume)
    (v₀ : L2Cylinder p q E) (hv₀ : (⇑v₀ : Cylinder3 p q → E) =ᵐ[volume] u₀)
    {T : ℝ} (hT₀ : 0 ≤ T)
    (hInit : (K₀ : ℝ) * ∑ α ∈ StripNorm.words (Fin 3) 6,
      (eLpNorm (cylinderJet ax α u₀) 2 volume).toReal ^ 2 < c*T) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ (U : ℕ → ℝ → L2Cylinder p q E) (limit : ℝ → L2Cylinder p q E) (C : ℝ),
      0 ≤ C ∧ TendstoUniformlyOn U limit atTop (Ioo (-τ) τ) ∧
      (∀ i t, t ∈ Ioo (-τ) τ → ‖U i t-limit t‖ ≤ C * (Cusp.Cartesian.smoothingBump 2 hr i).rOut) ∧
      (∀ i, U i 0 = v₀ ∧ ∀ t ∈ Ioo (-τ) τ,
        HasDerivAt (U i) (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U i t)) t ∧
        ∃ v : Cylinder3 p q → E, ContDiff ℝ ∞ (v ∘ cover3) ∧
          (⇑(U i t) : Cylinder3 p q → E) =ᵐ[volume] v ∧
          ∃ J : List (Fin 3) → L2Cylinder p q E,
            (∀ β, β.length ≤ 6 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β v) ∧
            (∑ β ∈ StripNorm.words (Fin 3) 6, ‖J β‖ ^ 2) ≤ T) := by
  obtain ⟨τ,hτ,U,hU⟩ := repo_approximate_common_time (fun _ : ℕ => r) (fun _ => hr) id
    (fun _ => hp) (fun _ => hq) f hf hfs hF Bf hBf hFb A K L hA hK hAs b hb
    B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA u₀ hu₀ hJ₀ v₀ hv₀ hT₀ hInit
  obtain ⟨C,hC,hpair⟩ := repo_pair_L2_rate f hf hfs A K L hA hK hAs b hb B hB K₀ L₀ hK₀ hL₀
    B₀ hsupp hc hCo hBS hBA (fun β hn hl => hF β hn (hl.trans (by decide))) Bf hBf hFb T hT₀ hτ
  have hn (J : List (Fin 3) → L2Cylinder p q E)
      (h : (∑ β ∈ StripNorm.words (Fin 3) 6, ‖J β‖^2) ≤ T) (β : List (Fin 3)) (hβ : β.length ≤ 6) :
      ‖J β‖^2 ≤ T :=
    (Finset.single_le_sum (f := fun β => ‖J β‖^2) (fun _ _ => sq_nonneg _) (StripNorm.mem_words.mpr hβ)).trans h
  have hpairs i j t (ht : t ∈ Ioo (-τ) τ) :
      ‖U i t-U j t‖ ≤ C * ((Cusp.Cartesian.smoothingBump 2 hr i).rOut + (Cusp.Cartesian.smoothingBump 2 hr j).rOut) := by
    refine hpair hr i hp hq hr j hp hq (U i) (U j) ((hU i).1.trans (hU j).1.symm) ?_ t ht
    intro s hs
    obtain ⟨_,hd,u,hu,hue,J,hJ,hJn⟩ := (hU i).2 s hs
    obtain ⟨_,he,v,hv,hve,Q,hQ,hQn⟩ := (hU j).2 s hs
    exact ⟨hd,he,u,v,J,Q,hu,hv,hue,hve,hJ,hQ,hn J hJn,hn Q hQn⟩
  obtain ⟨limit,hbound,hlim⟩ := uniform_limit_of_pair_radius_rate U (Ioo (-τ) τ)
    (fun i => (Cusp.Cartesian.smoothingBump 2 hr i).rOut)
    (Cusp.Cartesian.radius_tends_to_zero 2 hr) hpairs
  exact ⟨τ,hτ,U,limit,C,hC,hlim,hbound,fun i => ⟨(hU i).1,fun t ht => ((hU i).2 t ht).2⟩⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_approximate_L2_limit

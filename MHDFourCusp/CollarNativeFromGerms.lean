import MHDFourCusp.CollarNativeCutData
import MHDFourCusp.CollarNativeLocal

/-! Assemble the cutoff construction with the fixed normalized local
solver. The incoming data are described by their actual germs on
the wide slab, and the trace is unchanged on the inner slab. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CollarScaled
open Cusp FullShear Cusp.Chain Cusp.LocalConstruction Set Strip MeasureTheory
open scoped ContDiff Topology
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem native_from_germs {K A r η : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hr : 0 < r) (hη : 0 < η) (hΩ : Metric.ball rest η ⊆ Ω) (m : ℕ) :
    ∃ a > (0:ℝ), a = η/(2*(K+1)) ∧ ∃ ρ > (0:ℝ), ∃ J : Set Aux, IsCompact J ∧
      J ⊆ decode ⁻¹' Metric.ball rest η ∧ ∃ C ≥ (0:ℝ), ∀ (u : Point 2 → Aux) (ε : ℝ),
      ε ∈ Icc 0 a →
      (∀ x : Point 2, |x 0| ≤ 2*r → ContDiffAt ℝ ∞ u x) →
      (∀ x : Point 2, |x 0| ≤ 2*r → ∀ β : List (Fin 3), β.length ≤ m+6 → ‖mixed ax β u x‖ ≤ A) →
      (∀ x : Point 2, |x 0| ≤ 2*r → u (x+p • ax 1) = u x) →
      (∀ x : Point 2, |x 0| ≤ 2*r → u (x+q • ax 2) = u x) →
      (∀ x : Point 2, |x 0| ≤ 2*r → ‖Aug.physical (u x)‖ ≤ K ∧ Aug.passive (u x) = ε) →
      ∃ V : ℝ × Cylinder3 p q → Aux,
        let g := fun (z : ℝ × Point 2) => V (z.1,cover3 z.2)
        ContDiffOn ℝ ∞ g (Ioo (-ρ) ρ ×ˢ univ) ∧
        (∀ x : Point 2, |x 0| ≤ r → V (0,cover3 x) = u x) ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ x, V (t,x) ∈ J) ∧
        (∀ t ∈ Ioo (-ρ) ρ, ∀ y : Point 2, fderiv ℝ g (t,y) (1,0) +
          ∑ j : Fin 3, (Fin.cases longitudinal transverse : Fin 3 → Aux → Aux →L[ℝ] Aux) j (g (t,y))
            (fderiv ℝ g (t,y) (0,ax j)) = 0) ∧
        (∀ t ∈ Ioo (-ρ) ρ, ∀ β, β.length ≤ m → ∀ x,
          ‖cylinderJet ax β (fun x => V (t,x)) x‖ ≤ C) := by
  let a := η/(2*(K+1))
  have ha : 0 < a := div_pos hη (by positivity)
  have haK : a*K < η := by
    dsimp only [a]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (show 0 < 2*(K+1) by positivity)]
    nlinarith only [hη,hK,mul_nonneg hη.le hK]
  let G := decode ⁻¹' Metric.ball rest η
  let S := cutoffRange K a
  have hopen : IsOpen G := Metric.isOpen_ball.preimage decode_smooth.continuous
  obtain ⟨M,_,hD⟩ := normalized_cut_data (p := p) (q := q) (a := a) hr hK hA (m+6)
  obtain ⟨ρ,hρ,J,hJ,hJG,C,hC,hSolve⟩ := uniform_high_cylinder (p := p) (q := q)
    (G := G) (H := S) hopen (preimage_mono hΩ) (cutoffRange_compact K a)
    (cutoffRange_decode hK haK) m M M
  refine ⟨a,ha,rfl,ρ,hρ,J,hJ,hJG,C,hC,?_⟩
  intro u ε he hs hj hp hq hh
  obtain ⟨u₀,hu₀,htrace,htr,hmem,hbudget,hsU⟩ := hD u ε he hs hj hp hq hh
  have low : (∑ β ∈ StripNorm.words (Fin 3) 6,
      (eLpNorm (cylinderJet ax β u₀) 2 volume).toReal) ≤ M := by
    apply le_trans _ hbudget
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro β hb
      exact StripNorm.mem_words.mpr ((StripNorm.mem_words.mp hb).trans (by omega))
    · intro β _ _; exact ENNReal.toReal_nonneg
  obtain ⟨V,hV,hVtrace,hVrange,hVp,hVj⟩ := hSolve u₀ hu₀
    (fun β hβ => hmem β (hβ.trans (by omega))) low hmem hbudget htr hsU
  exact ⟨V,hV,fun x hx => (hVtrace _).trans (htrace x hx),
    hVrange,hVp,hVj⟩

end MHDFourCusp.MHD.CollarScaled
end
#print axioms MHDFourCusp.MHD.CollarScaled.native_from_germs

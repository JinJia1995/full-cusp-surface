import MHDFourCusp.CollarNativeHighOriginal
import MHDFourCusp.CollarNativeHighSup
import MHDFourCusp.CollarScaledSystem

/-! Uniform high-order smooth local existence for the fixed
normalized MHD system on the periodic cylinder. The initial
longitudinal support may vary; the constants depend only on the
energy budgets and state range. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CollarScaled
open Cusp Cusp.Chain MeasureTheory Set Strip LocalConstruction
open scoped ContDiff Topology
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local instance : MeasurableSpace Aux := borel Aux
local instance : BorelSpace Aux := ⟨rfl⟩

theorem zero_jet (β : List (Fin 3)) : cylinderJet ax β (fun _ : Cylinder3 p q => (0:Aux)) = 0 := by
  funext x
  unfold cylinderJet
  change mixed ax β (fun _ => (0:Aux)) (cylinderSection x) = 0
  exact congrFun (Reg.mixed_zero ax β) _

theorem uniform_high_cylinder {G H : Set Aux} (hG : IsOpen G) (hs : G ⊆ domain)
    (hH : IsCompact H) (hh : H ⊆ G) (m : ℕ) (M Mh : ℝ) :
    ∃ ρ > (0:ℝ), ∃ J : Set Aux, IsCompact J ∧ J ⊆ G ∧ ∃ C ≥ (0:ℝ),
      ∀ (u₀ : Cylinder3 p q → Aux), ContDiff ℝ ∞ (u₀ ∘ cover3) →
      (∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α u₀) 2 volume) →
      (∑ α ∈ StripNorm.words (Fin 3) 6, (eLpNorm (cylinderJet ax α u₀) 2 volume).toReal) ≤ M →
      (∀ α, α.length ≤ m+6 → MemLp (cylinderJet ax α u₀) 2 volume) →
      (∑ α ∈ StripNorm.words (Fin 3) (m+6), (eLpNorm (cylinderJet ax α u₀) 2 volume).toReal) ≤ Mh →
      (∃ R ≥ (1:ℝ), cylinderTruncate R u₀ = u₀) →
      (∀ x, u₀ x ∈ H) →
      ∃ U : ℝ × Cylinder3 p q → Aux,
        let g := fun (z : ℝ × Point 2) => U (z.1,cover3 z.2)
        ContDiffOn ℝ ∞ g (Ioo (-ρ) ρ ×ˢ univ) ∧
        (∀ x, U (0,x) = u₀ x) ∧
        (∀ t ∈ Icc (-ρ) ρ, ∀ x, U (t,x) ∈ J) ∧
        (∀ t ∈ Ioo (-ρ) ρ, ∀ y : Point 2, fderiv ℝ g (t,y) (1,0) +
          ∑ j : Fin 3, (Fin.cases longitudinal transverse : Fin 3 → Aux → Aux →L[ℝ] Aux) j (g (t,y))
            (fderiv ℝ g (t,y) (0,ax j)) = 0) ∧
        (∀ t ∈ Ioo (-ρ) ρ, ∀ β, β.length ≤ m → ∀ x,
          ‖cylinderJet ax β (fun x => U (t,x)) x‖ ≤ C) := by
  let period : Fin 2 → ℝ := ![p,q]
  have hp : ∀ j, 0 < period j := by
    intro j
    fin_cases j
    · exact (Fact.out : 0 < p)
    · exact (Fact.out : 0 < q)
  have hz (β : List (Fin 3)) (_ : β ≠ []) :
      MemLp (cylinderJet ax β (fun _ : Cylinder3 p q => (0:Aux))) 2 volume := by
    rw [zero_jet]; exact MemLp.zero
  have hZ (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ β, β.length ≤ n → ∀ x,
      ‖cylinderJet ax β (fun _ : Cylinder3 p q => (0:Aux)) x‖ ≤ C := by
    refine ⟨0,le_rfl,?_⟩
    intro β _ x
    rw [zero_jet]
    simp
  obtain ⟨ρ,hρ,J,hJ,hJG,T,hT,Ch,hCh,hSolve⟩ :=
    original_cylinder_high_energy_uniform (p := p) (q := q) (by norm_num : (0:ℝ)<1) period hp rfl rfl
      longitudinal transverse metric symmetric hG hs hH hh
      (fun _ : Cylinder3 p q => (0:Aux)) contDiff_const hz hZ M (m+6) Mh
  obtain ⟨C,hC,hSup⟩ := cylinder_high_sup (p := p) (q := q) (E := Aux)
  refine ⟨ρ,hρ,J,hJ,hJG,C*Ch,mul_nonneg hC hCh,?_⟩
  intro u₀ hu₀ hJu hM hJh hMh hcut hIni
  obtain ⟨U,LJ,hU,hU₀,hR,hP,_,hLJ,hHigh⟩ :=
    hSolve u₀ hu₀ hJu hM hJh hMh hcut (by simpa using hIni)
  refine ⟨U,hU,by simpa using hU₀,hR,hP,?_⟩
  intro t ht β hβ x
  let z := fun y : Point 2 => (t,y)
  have ht' := Ioo_subset_Icc_self ht
  have hf : ContDiff ℝ ∞ (fun y : Point 2 => U (t,cover3 y)) :=
    contDiffOn_univ.mp (hU.comp (show ContDiff ℝ ∞ z from contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y _ => ⟨ht,mem_univ _⟩))
  exact hSup (fun y => U (t,y)) hf m (LJ · t) Ch hCh
    (fun β _ => by simpa using hLJ t ht' β) (hHigh t ht') β hβ x

end MHDFourCusp.MHD.CollarScaled
end
#print axioms MHDFourCusp.MHD.CollarScaled.uniform_high_cylinder

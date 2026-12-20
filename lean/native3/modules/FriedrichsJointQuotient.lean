import FriedrichsSmoothRepresentative
import FriedrichsEnergyCutoffFlux

namespace Cusp.LocalConstruction
open Set Filter MeasureTheory Strip
open scoped Topology ContDiff
noncomputable section

variable {p q : ℝ}

/-- The product quotient descends joint continuity directly, without
using stronger spatial norms or invoking convergence of additional jets. -/
theorem continuous_of_joint_cylinder_lift {E : Type*} [TopologicalSpace E]
    (u : ℝ × Cylinder3 p q → E) (h : Continuous (fun z : ℝ × Point 2 => u (z.1,cover3 z.2))) :
    Continuous u := by
  let F : ℝ × (ℝ × ℝ) → Cylinder3 p q := fun z => (z.1, (z.2.1 : AddCircle p), (z.2.2 : AddCircle q))
  have hF : IsOpenQuotientMap F :=
    IsOpenQuotientMap.id.prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk)
  apply (IsOpenQuotientMap.id.prodMap hF).continuous_comp_iff.mp
  let G : ℝ × (ℝ × ℝ) → Point 2 := fun z => ![z.1,z.2.1,z.2.2]
  have hG : Continuous G := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  exact h.comp (continuous_fst.prodMk (hG.comp continuous_snd))

variable [Fact (0 < p)] [Fact (0 < q)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem energyCutoffDirection_zero (n : ℕ) (j : Fin 3) (x : Cylinder3 p q)
    (hx : x ∉ Icc (-2*((n:ℝ)+1)) (2*((n:ℝ)+1)) ×ˢ univ) :
    energyCutoffDirection n j x = 0 := by
  obtain ⟨y,rfl⟩ := cover3_surjective x
  let K : Set (Cylinder3 p q) := Icc (-2*((n:ℝ)+1)) (2*((n:ℝ)+1)) ×ˢ univ
  have hK : IsClosed K := isClosed_Icc.prod isClosed_univ
  have hc : Continuous (fun r : ℝ => cover3 (p := p) (q := q) (y+r • ax j)) :=
    continuous_cover3.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hx' : cover3 (p := p) (q := q) (y + (0:ℝ) • ax j) ∈ Kᶜ := by simpa only [zero_smul,add_zero] using hx
  have hn := hc.continuousAt (hK.isOpen_compl.mem_nhds hx')
  have hh : (fun r : ℝ => energyCutoff n (cover3 (p := p) (q := q) (y+r • ax j))) =ᶠ[𝓝 0] fun _ => 0 :=
    (show ∀ᶠ r : ℝ in 𝓝 0, cover3 (p := p) (q := q) (y+r • ax j) ∈ Kᶜ from hn).mono
      (fun _ hr => energyCutoff_zero n _ hr)
  exact (energyCutoff_hasDerivAt n j y).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hh)

theorem energyCutoffDirection_continuous (n : ℕ) (j : Fin 3) :
    Continuous (energyCutoffDirection (p := p) (q := q) n j) := by
  apply continuous_of_continuous_cylinder_lift
  let f := fun y : Point 2 => dataBump (y 0/((n:ℝ)+1))
  have hf : ContDiff ℝ ∞ f :=
    dataBump.contDiff.comp ((contDiff_apply ℝ ℝ 0).div_const _)
  convert (Cusp.Embedding.mixed_smooth ax [j] hf).continuous using 1
  funext y
  exact cylinderJet_cover3 ax [j] (energyCutoff (p := p) (q := q) n) y

theorem cylinder_integrable_compact_core (R : ℝ) (g : Cylinder3 p q → ℝ)
    (hc : Continuous g) (h0 : ∀ x ∉ Icc (-R) R ×ˢ univ, g x = 0) : Integrable g := by
  apply hc.integrable_of_hasCompactSupport
  exact (isCompact_Icc.prod isCompact_univ).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => by by_contra hn; exact hx (h0 x hn))
      (isClosed_Icc.prod isClosed_univ))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.continuous_of_joint_cylinder_lift
#print axioms Cusp.LocalConstruction.energyCutoffDirection_zero
#print axioms Cusp.LocalConstruction.cylinder_integrable_compact_core

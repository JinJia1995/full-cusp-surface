import FriedrichsRepoExactTruncationsUniform
import FriedrichsActualFinitePatch
import FriedrichsExactCompactRange
import FriedrichsTruncationLp
import FriedrichsRepoAllJetLimits
import FriedrichsRepoLimitDerivatives
import FriedrichsCylinderLimitC1
import FriedrichsLimitClass
import FriedrichsSmoothBootstrap

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Cartesian
open scoped ContDiff NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 1900
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [ProperSpace E] [FiniteDimensional ℝ E]
  [SecondCountableTopology (E →L[ℝ] E)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

open Filter
open scoped Topology
set_option maxHeartbeats 1650000

theorem repo_patched_cylinder_solution_uniform
    (hr : 0 < r) (hp : r ≤ p/2) (hq : r ≤ q/2)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (period : Fin 2 → ℝ) (hper : ∀ j, 0 < period j)
    (hp' : p = period 0) (hq' : q = period 1)
    (A₁ : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (Q : E → Cusp.LocalEnergy.Form E)
    (sys : Cusp.Branch.Symmetric A₁ D Q univ)
    {A : Fin 3 → E → E →L[ℝ] E} (hAD : A = Fin.cases A₁ D)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume) (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (K L : Fin 3 → ℝ≥0)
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
    (hF : ∀ β, β ≠ [] → MemLp (cylinderJet ax β f) 2 volume)
    (hFb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β, β.length ≤ n → ∀ x, ‖cylinderJet ax β f x‖ ≤ C)
    (M : ℝ) (F : ℝ) (hF₀ : ∀ x, ‖f x‖ ≤ F) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ (u₀ : Cylinder3 p q → E), ContDiff ℝ ∞ (u₀ ∘ cover3) →
      (∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α u₀) 2 volume) →
      (∑ α ∈ StripNorm.words (Fin 3) 6, (eLpNorm (cylinderJet ax α u₀) 2 volume).toReal) ≤ M →
      ∃ (U : ℝ × Cylinder3 p q → E) (V : ℕ → ℝ × Cylinder3 p q → E)
        (J : ℕ → List (Fin 3) → ℝ → L2Cylinder p q E),
        let s := Ioo (-(τ/4)) (τ/4)
        let g := fun (z : ℝ × Point 2) => U (z.1,cover3 z.2)
        ContDiffOn ℝ ∞ g (s ×ˢ univ) ∧ (∀ x, U (0,x) = f x + u₀ x) ∧
        (∀ t ∈ s, ∀ y : Point 2, fderiv ℝ g (t,y) (1,0) +
          ∑ j : Fin 3, A j (g (t,y)) (fderiv ℝ g (t,y) (0,ax j)) = 0) ∧
        (∀ n t, t ∈ s → (∑ β ∈ StripNorm.words (Fin 3) 6, ‖J n β t‖^2) ≤ T) ∧
        (∀ (n : ℕ) t, t ∈ s → ∀ β,
          (⇑(J n β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β (fun x => V n (t,x) - f x)) ∧
        (∀ t ∈ s, ∀ x : Point 2, ∀ n : ℕ, |x 0| < n →
          g =ᶠ[𝓝 (t,x)] (fun z : ℝ × Point 2 => V n (z.1,cover3 z.2))) := by
  subst A
  let A : Fin 3 → E → E →L[ℝ] E := Fin.cases A₁ D
  classical
  obtain ⟨τ,hτ,T,hT,hFamily⟩ := repo_exact_truncated_family_uniform hr hp hq f hf hfs (A := A)
    K L hA hK hAs b hb B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hc hCo hBS hBA hF hFb M
  obtain ⟨M₁,hM₁,hRange⟩ := cylinder_uniform_range_from_six (p := p) (q := q) (E := E) T F hT
  let H := Metric.closedBall (0:E) M₁
  have hH : IsCompact H := isCompact_closedBall _ _
  refine ⟨τ,hτ,T,hT,fun u₀ hu₀ hJu hMu => ?_⟩
  let R := {R : ℝ // 1 ≤ R}
  have hFam (s : R) := hFamily u₀ hu₀ hJu hMu s.1 s.2
  choose V P J h0 hCont hVs hVe hP hJ hMixed using hFam
  let W : ℝ → ℝ × Cylinder3 p q → E := fun r => if hr : 1 ≤ r then V ⟨r,hr⟩ else V ⟨1,le_rfl⟩
  have hW (r : ℝ) (hr : 1 ≤ r) : W r = V ⟨r,hr⟩ := dif_pos hr
  have hVal (r : R) (t : ℝ) (ht : t ∈ Ioo (-τ) τ) (β : List (Fin 3)) :
      (⇑(J r β t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β (fun x => V r (t,x) - f x) := by
    have hb : cylinderJet ax β (fun x => V r (t,x) - f x) = P r β ∘ (t,·) := by
      funext x
      exact congrFun (hMixed r t ht β) (cylinderSection x) |>.trans
        (congrArg (fun y => P r β (t,y)) (cover3_cylinderSection x))
    rw [hb]
    exact hP r t ht β
  have hWRange (r : ℝ) (hr : 1 ≤ r) (t : ℝ) (ht : t ∈ Ioo (-τ) τ) (x : Cylinder3 p q) :
      W r (t,x) ∈ H := by
    rw [hW r hr]
    let v := V (⟨r,hr⟩ : R)
    let u := fun y => v (t,y) - f y
    have hu : ContDiff ℝ ∞ (u ∘ cover3) := by
      have hF : ContDiff ℝ ∞ (fun y : Point 2 => v (t,cover3 y)) := by
        let i : Point 2 → ℝ × Point 2 := fun y => (t,y)
        have hi : ContDiff ℝ ∞ i := contDiff_const.prodMk contDiff_id
        exact contDiffOn_univ.mp ((hVs ⟨r,hr⟩).comp hi.contDiffOn
          (fun z _ => ⟨ht,mem_univ _⟩))
      exact hF.sub hfs
    have hm := hRange f u hF₀ hu (fun β => J ⟨r,hr⟩ β t)
      (fun β _ => hVal ⟨r,hr⟩ t ht β) (hJ ⟨r,hr⟩ t ht) x
    change f x + (v (t,x) - f x) ∈ H at hm
    rw [add_comm,sub_add_cancel] at hm
    exact hm
  obtain ⟨radius,U,hRadius,hUs,hU0,_,hUe,_,hEqual⟩ := actual_finite_patch hR₀ period hper hp' hq'
    A₁ D Q univ H sys hH (subset_univ _) f u₀ hτ W
    (fun r hr => by rw [hW r hr]; exact h0 ⟨r,hr⟩) hWRange
    (fun r hr => by rw [hW r hr]; exact hVs ⟨r,hr⟩)
    (fun r hr => by rw [hW r hr]; exact hVe ⟨r,hr⟩)
  have hs : Ioo (-(τ/4)) (τ/4) ⊆ Ioo (-τ) τ := Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨U,(fun n => W (radius n)),(fun n => J ⟨radius n,hRadius n⟩),
    hUs,hU0,hUe,fun n t ht => hJ _ t (hs ht),?_,hEqual⟩
  intro n t ht β
  dsimp only
  rw [hW (radius n) (hRadius n)]
  exact hVal _ t (hs ht) β

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_patched_cylinder_solution_uniform

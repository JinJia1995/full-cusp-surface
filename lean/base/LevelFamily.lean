import LevelInterval

/-!
# Compatibility is a consequence of scalar uniqueness

Different extensions of one physical solution can differ away from
the shared strip. It suffices for the two scalar labels to agree on
the common physical fiber. Differentiating only along that fiber gives
the same slope, hence the same spacing.
-/
namespace Cusp.StripNorm
open Set Filter Frame FromGraph Normal
open scoped Topology ContDiff
noncomputable section

variable {ι E κ D Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {X : ℝ → Ω → D} {r : D → Q ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E} {period : ι → D}
  {t₀ s T Tmax : ℝ}


def SameFibers (h : ∀ v : Ico t₀ (min T Tmax),
    SliceData e t a y b S X r θ l A U₀ period t₀ v) : Prop :=
  ∀ v w : Ico t₀ (min T Tmax), (w : ℝ) ≤ v → ∀ z, let x := X w z
    (h v).lo x = (h w).lo x ∧ (h v).hi x = (h w).hi x ∧
      EqOn (branchLabel e a l b U₀ (h v).u x) (branchLabel e a l b U₀ (h w).u x)
        (Icc ((h w).lo x) ((h w).hi x))

theorem Realizes.agree
    {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S X r θ l A U₀ period t₀ v}
    {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax}
    (ok : ∀ v, Realizes (h v) (g v)) (same : SameFibers h)
    (v w : Ico t₀ (min T Tmax)) (hw : (w : ℝ) ≤ v) (z : Ω) :
    (g v).φ (X w z) = (g w).φ (X w z) ∧ graphJ (g v).q X w z = graphJ (g w).q X w z := by
  obtain ⟨lo,hi,eq⟩ := same v w hw z
  obtain ⟨⟨inn,lab,_⟩,j⟩ := (ok v).inverse w ⟨w.property.1,hw⟩ z
  obtain ⟨⟨inn',_,unique⟩,j'⟩ := (ok w).inverse w ⟨w.property.1,le_rfl⟩ z
  rw [lo,hi] at inn
  have inc := Ioo_subset_Icc_self inn
  have hh := unique _ inc ((eq inc).symm.trans lab)
  have germ : branchLabel e a l b U₀ (h v).u (X w z) =ᶠ[𝓝 ((g w).φ (X w z))]
      branchLabel e a l b U₀ (h w).u (X w z) :=
    eq.eventuallyEq_of_mem (mem_of_superset (isOpen_Ioo.mem_nhds inn') Ioo_subset_Icc_self)
  refine ⟨hh,?_⟩
  rw [j,j',hh]
  exact congrArg Inv.inv (((branch_deriv (h v).bracket.smooth _ _).congr_of_eventuallyEq germ.symm).unique
    (branch_deriv (h w).bracket.smooth _ _))

variable [Fintype κ] [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace D]
  [FiniteDimensional ℝ E]

theorem realize_family
    (hX : Continuous (Function.uncurry X)) (hr : ContDiff ℝ ∞ r)
    (h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S X r θ l A U₀ period t₀ v)
    (same : SameFibers h) :
    ∃ (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax)
      (J : ℝ → Ω → ℝ), (∀ v, Realizes (h v) (g v)) ∧
      ∀ v : Ico t₀ (min T Tmax), ∀ τ ∈ Icc t₀ (v : ℝ), graphJ (g v).q X τ = J τ := by
  classical
  choose g ok using fun v : Ico t₀ (min T Tmax) =>
    (h v).realize hX hr (Tmax := Tmax) ⟨v.property.1,(lt_min_iff.mp v.property.2).2.le⟩
  let J := fun τ => if hτ : τ ∈ Ico t₀ (min T Tmax) then graphJ (g ⟨τ,hτ⟩).q X τ else 0
  refine ⟨g,J,ok,?_⟩
  intro v τ hτ
  have ht : τ ∈ Ico t₀ (min T Tmax) := ⟨hτ.1,hτ.2.trans_lt v.property.2⟩
  dsimp only [J]
  rw [dif_pos ht]
  exact funext fun z => (Realizes.agree ok same v ⟨τ,ht⟩ hτ.2 z).2

end
end Cusp.StripNorm

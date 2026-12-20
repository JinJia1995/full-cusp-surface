import PhysicalCusp

/-!
# Passing the physical estimates to a single field

Every point on the longitudinal line has the same time coordinate.
The label functions therefore agree on the entire line. This preserves
uniqueness of the root, while equality of first derivatives at the root
preserves the reconstructed graph value.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain FromGraph Normal SimpleWave Strip
open scoped Topology

variable {ι E κ : Type} {D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ}

theorem field_transfer (ax : Axes e t a y θ l lo up R) (b : Symbols ι E)
    (U₀ : E) (C : Corridor) (K : Set (Q ι E)) (c : ℝ)
    {t₀ tend : ℝ} {F : Ico t₀ tend → D → E} {field : D → E}
    (agree : ∀ v : Ico t₀ tend, ∀ x, θ x ∈ Icc t₀ (v : ℝ) → F v =ᶠ[𝓝 x] field)
    (range : ∀ v, RootRange ax b U₀ C (F v) t₀ v K)
    (pos : ∀ v, Increasing ax b C (F v) t₀ v)
    (bound : ∀ v : Ico t₀ tend, ∀ s ∈ Icc t₀ (v : ℝ), ∀ z p,
      p ∈ Icc (C.left s) (C.right s) → (1+c)⁻¹ ≤ branchSlope e a l b (F v) (ax.point s z) p) :
    (∀ v : Ico t₀ tend, RootRange ax b U₀ C field t₀ v K) ∧
    (∀ v : Ico t₀ tend, Increasing ax b C field t₀ v) ∧
    (∀ s ∈ Ico t₀ tend, ∀ z p, p ∈ Icc (C.left s) (C.right s) →
      (1+c)⁻¹ ≤ branchSlope e a l b field (ax.point s z) p) := by
  have line (v : Ico t₀ tend) (s : ℝ) (hs : s ∈ Icc t₀ (v : ℝ)) (z : Icc lo up) (p : ℝ) :
      F v =ᶠ[𝓝 (ax.labelLine s z p)] field :=
    agree v _ (by rwa [(ax.labelLine_coord s z p).1])
  have slope (v : Ico t₀ tend) (s : ℝ) (hs : s ∈ Icc t₀ (v : ℝ)) (z : Icc lo up) (p : ℝ) :
      branchSlope e a l b (F v) (ax.point s z) p = branchSlope e a l b field (ax.point s z) p :=
    congrArg b.ℓ (Germ.mixed_eventuallyEq e [a] (line v s hs z p)).eq_of_nhds
  refine ⟨?_,?_,?_⟩
  · intro v s hs z p
    have label : branchLabel e a l b U₀ (F v) (ax.point s z) =
        branchLabel e a l b U₀ field (ax.point s z) :=
      funext fun u => congrArg (fun q => b.ℓ (q-U₀)) (line v s hs z u).eq_of_nhds
    have jet : physicalJet e (F v) (ax.labelLine s z p) = physicalJet e field (ax.labelLine s z p) :=
      Prod.ext (line v s hs z p).eq_of_nhds (funext fun j =>
        (Germ.mixed_eventuallyEq e [j] (line v s hs z p)).eq_of_nhds)
    have graph : levelGraph e a y l b (F v) (fun _ => p) (ax.point s z) =
        levelGraph e a y l b field (fun _ => p) (ax.point s z) :=
      congrArg (recover a y b) jet
    have h := range v s hs z p
    dsimp only at h
    rw [label,slope v s hs z p,graph] at h
    exact h
  · intro v s hs z p hp
    exact (pos v s hs z p hp).trans_eq (slope v s hs z p)
  · intro s hs z p hp
    let v : Ico t₀ tend := ⟨s,hs⟩
    have hv : s ∈ Icc t₀ (v : ℝ) := ⟨hs.1,le_rfl⟩
    exact (bound v s hv z p hp).trans_eq (slope v s hv z p)

end Cusp.StripNorm

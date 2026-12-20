import LevelCell
import LevelRecover

/-!
# Graph intervals constructed from physical solutions

The physical data specify two endpoints on each fiber, the equation at
the selected physical point, and the symbol identities there. We first
solve the scalar equation for the position. Only then do we construct the
full graph. For different end times, uniqueness on a common fiber and
agreement of the physical first jets identify the spacings.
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

structure Medium (b : Symbols ι E) (S : Q ι E → LocalEnergy.Form E) (q : Q ι E) : Prop where
  regular : b.RegularAt q
  smooth : ∀ᶠ p in 𝓝 (Symbols.uk q), ContDiffAt ℝ ∞ b.R p
  metric : DifferentiableAt ℝ S q
  nonneg : ∀ v, 0 ≤ S q v v
  symm : ∀ v w, S q v w = S q w v
  normal : ∀ v w, S q v ((b.coeff q).M w) = S q w ((b.coeff q).M v)
  transverse : ∀ i v w, S q v ((b.coeff q).D i w) = S q w ((b.coeff q).D i v)

/-- In the two tests at position p the constant function is used only
to evaluate the physical point and its first jet. No derivative of the
unknown position function is an input. -/
structure SliceData (e : κ → D) (t a : κ) (y : ι → κ) (b : Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (X : ℝ → Ω → D) (r : D → Q ι E)
    (θ l : D →L[ℝ] ℝ) (A : E → E →L[ℝ] E) (U₀ : E) (period : ι → D) (t₀ s : ℝ) where
  u : D → E
  lo : D → ℝ
  hi : D → ℝ
  B : Set (ℝ × ℝ)
  bracket : Bracket e a θ l b U₀ u period lo hi B
  contains : ∀ τ ∈ Icc t₀ s, ∀ z, (θ (X τ z),l (X τ z)) ∈ B
  law : ∀ τ ∈ Icc t₀ s, ∀ z p,
    let x := X τ z
    InnerRoot (branchLabel e a l b U₀ u x) (lo x) (hi x) (l x) p →
    LevelLaw e t a y b r (fun _ => p) l u A U₀ x ∧
      Medium b S (levelGraph e a y l b u (fun _ => p) x)

structure Realizes (h : SliceData e t a y b S X r θ l A U₀ period t₀ s)
    (g : GraphInterval e t a y b S X r l A U₀ period t₀ Tmax) : Prop where
  stop : g.stop = s
  physical : g.U = h.u
  inverse : ∀ τ ∈ Icc t₀ s, ∀ z,
    let x := X τ z
    InnerRoot (branchLabel e a l b U₀ h.u x) (h.lo x) (h.hi x) (l x) (g.φ x) ∧
    graphJ g.q X τ z = (branchSlope e a l b h.u x (g.φ x))⁻¹

variable [Fintype κ] [TopologicalSpace Ω] [CompactSpace Ω] [CompleteSpace D]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 4500000 in
theorem SliceData.realize (h : SliceData e t a y b S X r θ l A U₀ period t₀ s)
    (hX : Continuous (Function.uncurry X)) (hr : ContDiff ℝ ∞ r) (hs : s ∈ Icc t₀ Tmax) :
    ∃ g : GraphInterval e t a y b S X r l A U₀ period t₀ Tmax, Realizes h g := by
  let P := Function.uncurry X '' (Icc t₀ s ×ˢ (univ : Set Ω))
  have hp : IsCompact P := (isCompact_Icc.prod isCompact_univ).image hX
  have mem (τ) (hτ : τ ∈ Icc t₀ s) (z) : X τ z ∈ P := ⟨(τ,z),⟨hτ,mem_univ _⟩,rfl⟩
  let π := fun x => (θ x,l x)
  have sub : π '' P ⊆ h.B := by
    rintro _ ⟨_,⟨⟨τ,z⟩,⟨hτ,_⟩,rfl⟩,rfl⟩
    exact h.contains τ hτ z
  obtain ⟨Φ,hΦ,per,roots⟩ := h.bracket.select (hp.image (θ.continuous.prodMk l.continuous)) sub
  have near (x) (hx : x ∈ P) := roots x (mem_image_of_mem π hx)
  have pos (x) (hx : x ∈ P) : 0 < branchSlope e a l b h.u x (Φ x) :=
    h.bracket.slope x (sub (mem_image_of_mem π hx)) _ (Ioo_subset_Icc_self (near x hx).self_of_nhds.1)
  have point (x) (hx : x ∈ P) : LevelLaw e t a y b r Φ l h.u A U₀ x ∧
      Medium b S (levelGraph e a y l b h.u Φ x) := by
    obtain ⟨⟨τ,z⟩,⟨hτ,_⟩,rfl⟩ := hx
    obtain ⟨law,med⟩ := h.law τ hτ z _ (near _ (mem τ hτ z)).self_of_nhds
    exact ⟨⟨law.time,law.label,law.transverse,law.solution,law.matrix,law.normalized,
      law.kernel,law.regular,law.plane,law.spacing⟩,med⟩
  obtain ⟨q,hq,pq,same⟩ := levelGraph_extend hp hΦ h.bracket.smooth pos
    (fun x hx => (point x hx).2.smooth)
  have eqn (τ) (hτ : τ ∈ Icc t₀ s) (z) : AtPoint e t a y b q r Φ l h.u A U₀ S (X τ z) := by
    have hx := mem τ hτ z
    obtain ⟨law,med⟩ := point _ hx
    obtain ⟨chart,hj,_⟩ := law.chart hΦ h.bracket.smooth
      ((near _ hx).mono fun _ hz => hz.2.1) (pos _ hx) (same _ hx)
    have ker := law.kernel
    rw [← (same _ hx).eq_of_nhds] at med ker
    exact ⟨chart,hq,hr,hΦ,med.regular,hj,ker,med.metric,med.nonneg,med.symm,med.normal,med.transverse⟩
  refine ⟨⟨s,hs,q,Φ,h.u,fun i => pq _ (h.bracket.label i) (per i) (h.bracket.periodic i),
    eqn⟩,rfl,rfl,?_⟩
  intro τ hτ z
  exact ⟨(near _ (mem τ hτ z)).self_of_nhds,
    congrArg (fun v : Q ι E => v.2.1.1) (same _ (mem τ hτ z)).eq_of_nhds⟩

end
end Cusp.StripNorm

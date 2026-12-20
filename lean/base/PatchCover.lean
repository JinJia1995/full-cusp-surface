import SpectralEntry
import CoreWalls

/-!
# Matching on a fixed neighborhood of the reference position

For a common reference chart the only unknown location in the matching
test is the actual position. Project the physical comparison onto the
label and use the reference slope to estimate this displacement. Thus
it suffices to cover a fixed interval around the reference position.
-/
namespace Cusp.Reg
open Entry FromGraph Frame StripNorm Strip Chain Set Filter
open scoped ContDiff Topology
noncomputable section

variable {D I : Type*} {κ E ι : Type} [DecidableEq κ] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {e : κ → D} {t a : κ}
  {o : ℝ → D} {L : Point n →L[ℝ] D}
  {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {u v : I → D → E} {φ ψ : I → D → ℝ} {q r : I → D → Q ι E}
  {k : Fin (n+1)} {X : ℝ → Icc lo up → D}

/-- The regular comparison uses the prescribed reference at every
point. The image of the actual chart lies in the comparison cell. -/
def PatchCover (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
    {R : Region e t o L E K N w.L} (P : MovingRegion R k) (U V : D → E)
    (X : ℝ → Icc lo up → D) (τ : ℝ) (T : Set (Icc lo up))
    (r₀ : D → Q ι E) (Ψ : D → ℝ) : Prop :=
  τ ∈ Icc R.start R.stop ∧
  ∃ (Φ₁ : D → ℝ) (Q₁ : D → Q ι E),
    (∀ z ∈ T, ∃ i, x i = X τ z ∧ u i = U ∧ v i = V ∧ φ i = Φ₁ ∧ ψ i = Ψ ∧
      q i = Q₁ ∧ r i = r₀) ∧
    sliceMap k (o τ) L l Φ₁ '' (Subtype.val '' T) ⊆ Icc (P.d.left τ) (P.d.right τ)

omit [DecidableEq κ] [Fintype κ] in
theorem PatchCover.displacement
    (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r) (i : I) {η : ℝ}
    (small : let p := graphMap e a l (φ i) (x i)
      |b.ℓ (u i p) - b.ℓ (v i p)| ≤ w.c * η) :
    |φ i (x i) - ψ i (x i)| ≤ η := by
  let idℝ := ContinuousLinearMap.id ℝ ℝ
  have label : idℝ ((b.ℓ ∘ u i) (graphMap e a l (φ i) (x i)) - b.ℓ U₀) =
      idℝ ((b.ℓ ∘ v i) (graphMap e a l (ψ i) (x i)) - b.ℓ U₀) := by
    have hu : (q i (x i)).1 = u i (graphMap e a l (φ i) (x i)) :=
      (w.actual i).physical.pull.eq_of_nhds
    have hv : (r i (x i)).1 = v i (graphMap e a l (ψ i) (x i)) :=
      (w.reference i).physical.pull.eq_of_nhds
    rw [Function.comp_apply,Function.comp_apply,← hu,← hv,← map_sub,← map_sub,
      (w.actual i).label.self_of_nhds,(w.reference i).label.self_of_nhds]
  have slope (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      w.c ≤ idℝ (mixed e [a] (b.ℓ ∘ v i) (fiberPoint e a l (φ i) (ψ i) (x i) s)) := by
    rw [ValuePair.project e [a] (w.hv i) b.ℓ]
    exact w.slope i s hs
  refine (entry_shift (b.ℓ.contDiff.comp (w.hv i)) w.positive label slope).trans ?_
  rw [Real.norm_eq_abs,show ‖idℝ‖ = 1 from ContinuousLinearMap.norm_id,one_div,
    inv_mul_le_iff₀ w.positive]
  exact small

variable [CompleteSpace E]

set_option maxHeartbeats 1800000 in
/-- A single initial mass threshold works at every comparison time
and for every subset of a slice, including the empty set. -/
theorem PatchCover.budget
    (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
    {R : Region e t o L E K N w.L} (P : MovingRegion R k)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ τ z, X τ z = o τ + L z.val)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R k U V →
    mass e t N R.lo R.up o L U V R.start ≤ δ^2 →
    ∀ τ T r₀ Ψ W m M, PatchCover w P U V X τ T r₀ Ψ → ContDiff ℝ ∞ Ψ →
    (∀ z ∈ T, ∀ p : ℝ, |p-Ψ (X τ z)| ≤ η → p ∈ Icc m M ∧
      Related κ n W U (X τ z + (p-l (X τ z)) • e a)) →
    PhysicalMatch w P U V X τ T r₀ Ψ W m M := by
  obtain ⟨δ,hδ,close⟩ := P.level_closeness b.ℓ (mul_pos w.positive hη)
  refine ⟨Real.sqrt δ,Real.sqrt_pos.mpr hδ,?_⟩
  rintro U V sol init τ T r₀ Ψ W m M ⟨hτ,Φ₁,Q₁,cover,inside⟩ hΨ fit
  rw [Real.sq_sqrt hδ.le] at init
  refine ⟨hτ,Φ₁,Ψ,Q₁,r₀,cover,inside,hΨ,?_⟩
  intro z hz
  obtain ⟨i,hi,hu,hv,hφ,hψ,_,hr⟩ := cover z hz
  let d := sliceMap k (o τ) L l Φ₁ z.val
  have hd : d ∈ Icc (P.d.left τ) (P.d.right τ) :=
    inside (mem_image_of_mem _ (mem_image_of_mem _ hz))
  have loc : o τ + L d = graphMap e a l (φ i) (x i) := by
    rw [hi,hφ,hx]
    exact slice_graph hL z.val
  have val := close U V sol init τ hτ d hd 0 (fun x => by rw [add_zero])
    (fun x => by rw [add_zero]) [] (by simp) (by simp)
  rw [add_zero,loc] at val
  have shift : |φ i (x i) - ψ i (x i)| ≤ η := by
    apply PatchCover.displacement w i
    rw [hu,hv]
    exact val
  rw [hi,hφ,hψ] at shift
  obtain ⟨here,rel⟩ := fit z hz _ shift
  have ref := w.reference i
  rw [hi,hv,hψ,hr] at ref
  have rate := w.slope i 0 (left_mem_Icc.mpr zero_le_one)
  rw [fiber_zero,hv,hψ,hi] at rate
  refine ⟨V,Ψ (X τ z),Ψ (X τ z),ref,sol.regular.hv,here,rel,Or.inl EventuallyEq.rfl,
    ⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,?_⟩
  intro p hp
  rw [le_antisymm hp.2 hp.1]
  exact w.positive.trans_le rate

end
end Cusp.Reg

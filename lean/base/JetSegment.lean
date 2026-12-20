import EntryTransfer

/-!
# Comparing the spatial first jet on a longitudinal segment

The entire segment stays in the given physical interval. For each
component of the jet, differentiation along the segment appends one
longitudinal derivative. The product and function norms are maximum
norms, so the same constant bounds all components together.
-/
namespace Cusp.Entry
open Set FromGraph Chain
open scoped ContDiff

variable {κ ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {a : κ} {l : D →L[ℝ] ℝ} {x : D} {m M : ℝ}

theorem segment_mem {φ ψ : D → ℝ} {s : ℝ}
    (hp : φ x ∈ Icc m M) (hq : ψ x ∈ Icc m M) (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ r ∈ Icc m M, fiberPoint e a l φ ψ x s = x + (r-l x) • e a := by
  have hr := (convex_Icc m M) hp hq hs.1 (sub_nonneg.mpr hs.2) (by ring)
  simp only [smul_eq_mul] at hr
  refine ⟨_,hr,?_⟩
  rw [fiberPoint,graphMap,add_assoc,smul_smul,← add_smul]
  rw [show ψ x - l x + s * (φ x - ψ x) = s * φ x + (1-s) * ψ x - l x by ring]

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {y : ι → κ} {V : D → E} {t : κ} {L : ℝ}

theorem jet_segment (smooth : ContDiff ℝ ∞ V) (ha : a ≠ t) (hy : ∀ i, y i ≠ t)
    (bound : ∀ p ∈ Icc m M, ∀ α : List κ, α.length ≤ 2 → t ∉ α →
      ‖mixed e α V (x + (p-l x) • e a)‖ ≤ L)
    {p q : ℝ} (hp : p ∈ Icc m M) (hq : q ∈ Icc m M) :
    ‖spatialJet e a y V (x + (p-l x) • e a) -
      spatialJet e a y V (x + (q-l x) • e a)‖ ≤ L * |p-q| := by
  have step (α : List κ) (hα : α.length ≤ 1) (ht : t ∉ α) :
      ‖mixed e α V (x + (p-l x) • e a) - mixed e α V (x + (q-l x) • e a)‖ ≤ L * |p-q| := by
    refine entry_transport (e := e) (a := a) (l := l) (x := x)
      (Φ := fun _ => p) (Ψ := fun _ => q) (Composition.smooth e α smooth) ?_
    intro s hs
    obtain ⟨r,hr,loc⟩ := segment_mem (e := e) (a := a) (l := l) (x := x)
      (φ := fun _ => p) (ψ := fun _ => q) hp hq hs
    rw [loc,← Embedding.mixed_append]
    exact bound r hr _ (by simpa using hα) (by simp [ht,Ne.symm ha])
  have hL : 0 ≤ L := (norm_nonneg _).trans (bound p hp [] (by simp) (by simp))
  refine max_le (step [] (by simp) (by simp))
    (max_le (step [a] (by simp) (by simp [Ne.symm ha])) ?_)
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hL (abs_nonneg _))).mpr
    fun i => step [y i] (by simp) (by simp [Ne.symm (hy i)])

end Cusp.Entry

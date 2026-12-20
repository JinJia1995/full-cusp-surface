import CellWeak
import StrongTime

/-!
# Continuous weak spatial derivatives on a fixed cell

A single tail of the sequence controls the sum of squares at every
time in the interval. Thus each spatial derivative converges uniformly
in time in the cell L² norm. At each fixed time the limit satisfies
the weak derivative identities, with the field prescribed by the
pointwise limit of the empty word.
-/
namespace Cusp.Reg
open Set Filter MeasureTheory Strip
open scoped ContDiff Topology

variable {D : Type*} {E κ : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Fintype κ] [DecidableEq κ] {n : ℕ}

set_option maxHeartbeats 1500000 in
theorem uniform_weak_cell (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (ho : Continuous o) (b : ℝ)
    (V : ℕ → D → E) (sm : ∀ i, ContDiff ℝ ∞ (V i))
    (cau : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ s ∈ Icc 0 b,
      mass e t N lo up o L (V i) (V j) s ≤ ε)
    (F : D → E)
    (point : ∀ s ∈ Icc 0 b, ∀ z : Icc lo up,
      Tendsto (fun i => V i (liftCell lo up o L s z)) atTop (𝓝 (F (liftCell lo up o L s z))))
    (h : lo ≤ up) :
    ∃ J : ℝ → List κ → Lp E 2 (Cell.cellVolume lo up),
      (∀ s ∈ Icc 0 b, WeakCell e t N lo up o L s F (J s)) ∧
      (∀ α ∈ Cell.spatialWords t (N+1), ContinuousOn (fun s => J s α) (Icc 0 b) ∧
        TendstoUniformlyOn (fun i s => smoothJet e lo up o L s (V i) (sm i) α)
          (fun s => J s α) atTop (Icc 0 b)) := by
  let W := Cell.spatialWords t (N+1)
  let U := fun α i s => smoothJet e lo up o L s (V i) (sm i) α
  let J := fun s α => limUnder atTop (fun i => U α i s)
  have conv (α) (hα : α ∈ W) : TendstoUniformlyOn (U α) (fun s => J s α) atTop (Icc 0 b) := by
    have seq : UniformCauchySeqOn (U α) atTop (Icc 0 b) := by
      refine Metric.uniformCauchySeqOn_iff.mpr ?_
      intro ε hε
      obtain ⟨k,small⟩ := cau ((ε/2)^2) (sq_pos_of_pos (half_pos hε))
      refine ⟨k,?_⟩
      intro i hi j hj s hs
      have total : (∑ β ∈ W, ‖U β i s - U β j s‖^2) ≤ (ε/2)^2 :=
        (mass_eq_jet_sum e t N lo up o L s _ _ (sm i) (sm j)).symm.le.trans (small i hi j hj s hs)
      have one : ‖U α i s - U α j s‖^2 ≤ (ε/2)^2 :=
        (Finset.single_le_sum (f := fun β => ‖U β i s - U β j s‖^2)
          (fun _ _ => sq_nonneg _) hα).trans total
      rw [dist_eq_norm]
      exact (le_of_sq_le_sq one (half_pos hε).le).trans_lt (half_lt_self hε)
    exact seq.tendstoUniformlyOn_of_tendsto (fun _ hs => (seq.cauchySeq hs).tendsto_limUnder)
  refine ⟨J,?_,?_⟩
  · intro s hs
    exact weak_cell_of_jets e t N lo up o L s V sm (J s)
      (fun α hα => (conv α hα).tendsto_at hs) F (point s hs) h
  · intro α hα
    refine ⟨(conv α hα).continuousOn ?_,conv α hα⟩
    exact Eventually.of_forall fun i =>
      (smoothJet_continuous e lo up o L ho (V i) (sm i) α).continuousOn

end Cusp.Reg

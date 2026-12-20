import FullCuspCutoff

/-!
# A comparison tube from the distance to a causal past

The regularized distance supplies an oriented cutoff. Compactness of the
past gives a common state neighborhood and a finite box on the periodic
lift. The box is deliberately larger than the support of the cutoff.
-/

namespace Cusp.FullBoundary
open Set Filter Cartesian Strip
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Problem n E} {d f : Development P} {p : Space n}

theorem coordinate_bound {K : Set (Space n)} (hk : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ q ∈ K, ∀ j, |position q j| < R := by
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn (continuousOn_id (s := K))
  refine ⟨max b 0+1,by positivity,fun q hq j => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm q (some j)).trans_lt
    (((hb q hq).trans (le_max_left b 0)).trans_lt (lt_add_one _))

theorem bound_faces {R : ℝ} {z v : Icc (fun _ : Fin (n+1) => -R) (fun _ => R)}
    {j : Fin (n+1)} (pair : StripNorm.cellPair _ _ j z v) : z.val j = -R ∧ v.val j = R := by
  have e := congrFun pair j
  simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] at e
  have l : -R ≤ z.val j := z.prop.1 _
  have u : v.val j ≤ R := v.prop.2 _
  constructor <;> linarith

theorem Distance.tube (a : Distance d p) (hp : p ∈ d.dom)
    (compact : IsCompact (past P.B d.sol p)) (common : past P.B d.sol p ⊆ f.dom) :
    Nonempty (Tube d f p) := by
  let S := past P.B d.sol p
  have fit : S ⊆ downstairs d.dom ∩ downstairs f.dom :=
    fun _ hq => ⟨Or.inr (d.contains_past hp hq), Or.inr (common hq)⟩
  obtain ⟨δ,hδ,sub⟩ := compact.exists_cthickening_subset_open (d.relative.inter f.relative) fit
  let K := Metric.cthickening δ S ∩ world n
  have closed : IsClosed (world n) := isClosed_le continuous_const (time n).continuous
  have cp : IsCompact K := IsCompact.inter_right compact.cthickening closed
  have shared : K ⊆ d.dom ∩ f.dom := fun _ hq =>
    ⟨omit_neg hq.2 (sub hq.1).1,omit_neg hq.2 (sub hq.1).2⟩
  have contained : S ⊆ K := fun q hq =>
    ⟨Metric.mem_cthickening_of_dist_le q q δ S hq (by simpa using hδ.le),
      d.nonneg (d.contains_past hp hq)⟩
  obtain ⟨R,hR,box⟩ := coordinate_bound cp
  obtain ⟨r,hr,⟨cut⟩⟩ := a.cutoff (d.nonneg hp) δ hδ
  have off (q : Space n) (tq : time n q ∈ Icc 0 (time n p)) (out : q ∉ K) :
      cut.χ =ᶠ[𝓝 q] 0 := by
    refine cut.outside q tq (le_of_not_gt ?_)
    intro near
    obtain ⟨v,mem,_,dist⟩ := a.closest q tq
    exact out ⟨Metric.mem_cthickening_of_dist_le q v δ S mem (dist.le.trans (near.le.trans hr.2)),tq.1⟩
  refine ⟨⟨K,cp,shared,fun _ => -R,fun _ => R,fun _ => neg_lt_self hR,cut.χ,
    cut.smooth,cut.nonneg,?_,off,?_,?_⟩⟩
  · intro q hq
    exact ⟨⟨fun j => (abs_lt.mp (box q (contained hq) j)).1.le,
      fun j => (abs_lt.mp (box q (contained hq) j)).2.le⟩,cut.covers q hq⟩
  · intro t ht j z v pair
    obtain ⟨lo,up⟩ := bound_faces pair
    have face (q : Point n) (far : |q j| = R) : cut.χ (atSlice t q) = 0 := by
      apply (off _ (by rw [atSlice_time]; exact Ioc_subset_Icc_self ht) _).eq_of_nhds
      intro mem
      have bd := box _ mem j
      rw [atSlice_pos,far] at bd
      exact lt_irrefl _ bd
    exact ⟨face z.val (by rw [lo,abs_neg,abs_of_pos hR]),face v.val (by rw [up,abs_of_pos hR])⟩
  · intro q _ tq v hv
    rcases lt_or_ge (a.D q) r with h|h
    · exact cut.oriented q tq h v hv
    · rw [(cut.outside q (Ioc_subset_Icc_self tq) h).fderiv_eq (𝕜 := ℝ)]
      simp

end
end Cusp.FullBoundary

#print axioms Cusp.FullBoundary.Distance.tube

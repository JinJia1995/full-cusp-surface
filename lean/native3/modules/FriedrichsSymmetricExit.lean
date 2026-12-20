import FriedrichsEnergyBarrier

namespace Cusp.LocalConstruction
open Set

/-- A strict bound proved on any symmetric open prefix prevents a first
exit of a continuous path. This lets us use exact ODE identities only
where the auxiliary clipping is inactive. -/
theorem symmetric_prefix_prevents_exit
    {Y : Type*} [NormedAddCommGroup Y] (U : ℝ → Y) {A R C : ℝ}
    (hCR : C < R) (h0 : ‖U 0‖ < R)
    (hU : ContinuousOn U (Ioo (-A) A))
    (hpre : ∀ a, 0 < a → a ≤ A →
      (∀ t ∈ Ioo (-a) a, ‖U t‖ < R) → ∀ t ∈ Ioo (-a) a, ‖U t‖ ≤ C) :
    ∀ t ∈ Ioo (-A) A, ‖U t‖ < R := by
  intro t ht
  by_contra! hbad
  have hcut : |t| < A := abs_lt.mpr ht
  let S := Icc (-|t|) |t| ∩ (fun v => ‖U v‖) ⁻¹' Ici R
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hU.norm.mono (fun v hv => ⟨by linarith [hv.1], hv.2.trans_lt hcut⟩)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left
  have htt : t ∈ S := ⟨⟨neg_abs_le _, le_abs_self _⟩,hbad⟩
  obtain ⟨y,hy,hymin⟩ := hs.exists_isMinOn ⟨t,htt⟩ continuous_abs.continuousOn
  have hy₀ : y ≠ 0 := fun e => (not_le_of_gt h0) (e ▸ hy.2)
  have ha : 0 < |y| := abs_pos.mpr hy₀
  have hay : |y| ≤ |t| := hymin htt
  have hyA : |y| < A := hay.trans_lt hcut
  have hpre' v (hv : v ∈ Ioo (-|y|) |y|) : ‖U v‖ < R := by
    by_contra! hn
    have hv' : |v| < |y| := abs_lt.mpr hv
    exact (not_le_of_gt hv') (hymin ⟨⟨by linarith [hv.1], hv.2.le.trans hay⟩, hn⟩)
  have hbound := hpre |y| ha hyA.le hpre'
  have hclose : y ∈ closure (Ioo (-|y|) |y|) := by
    rw [closure_Ioo (by linarith)]
    exact ⟨neg_abs_le _, le_abs_self _⟩
  have hsA : Ioo (-|y|) |y| ⊆ Ioo (-A) A :=
    fun v hv => ⟨by linarith [hv.1], hv.2.trans hyA⟩
  have hyI : y ∈ Ioo (-A) A := abs_lt.mp hyA
  letI := mem_closure_iff_nhdsWithin_neBot.mp hclose
  have hlim : ‖U y‖ ≤ C :=
    le_of_tendsto_of_tendsto ((hU.norm y hyI).mono hsA) tendsto_const_nhds
      (Filter.mem_of_superset self_mem_nhdsWithin hbound)
  exact (not_le_of_gt hCR) (hy.2.trans hlim)

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.symmetric_prefix_prevents_exit

import JetDomain

/-!
# A compact range for the full physical jet

The equation determines the time derivative from the spatial jet.
A bound on this pair controls every component of the full jet.
Intersecting the resulting closed ball with the spatial constraint
keeps the denominator positive and the polarization smooth.
-/
namespace Cusp.Entry
open Set Frame Normal FromGraph StripNorm
open scoped ContDiff

variable {ι κ E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a t : κ} {y : ι → κ} {b : Symbols ι E}
  {A : E → E →L[ℝ] E} {S : Q ι E → LocalEnergy.Form E}
  {K : Set (Q ι E)} {M H : ℝ}

theorem JetDomain.full (dom : JetDomain b A K) (test : UniformTest b S K M H)
    (dirs : ∀ i, i ≠ t → i = a ∨ ∃ j, y j = i) :
    ∃ B : Set (E × (κ → E)), IsCompact B ∧ (∀ p ∈ B, b.ℓ (p.2 a) ≠ 0) ∧
      (∀ p ∈ B, ContDiffAt ℝ ∞ b.R (Symbols.uk (recover a y b p))) ∧
      ∀ p : E × (κ → E), (p.1,p.2 a,fun i => p.2 (y i)) ∈ dom.P →
        p.2 t = evolution b A (p.1,p.2 a,fun i => p.2 (y i)) → p ∈ B := by
  let spatial (p : E × (κ → E)) := (p.1,p.2 a,fun i => p.2 (y i))
  have proj : Continuous spatial :=
    continuous_fst.prodMk (((continuous_apply a).comp continuous_snd).prodMk
      (continuous_pi fun i => (continuous_apply (y i)).comp continuous_snd))
  have time : ContinuousOn (evolution b A) dom.P :=
    fun p hp => (evolution_smooth (dom.hA p hp) (dom.hD p hp)).continuousAt.continuousWithinAt
  have pair : ContinuousOn (fun z => (z,evolution b A z)) dom.P :=
    continuousOn_id.prodMk time
  obtain ⟨L,hL⟩ := dom.compact.exists_bound_of_continuousOn pair
  let B := Metric.closedBall (0 : E × (κ → E)) L ∩ spatial ⁻¹' dom.P
  have compact : IsCompact B :=
    (isCompact_closedBall _ _).inter_right (dom.compact.isClosed.preimage proj)
  refine ⟨B,compact,fun p hp => (dom.den (spatial p) hp.2).ne',?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,eq⟩ := dom.inside (spatial p) hp.2
    change ContDiffAt ℝ ∞ b.R (jetUK b (spatial p))
    rw [← eq]
    exact (test.regular z (interior_subset hz)).R
  · intro p hp ht
    refine ⟨?_,hp⟩
    have bound := hL (spatial p) hp
    have space : ‖spatial p‖ ≤ L := (norm_fst_le _).trans bound
    have rest : ‖(spatial p).2‖ ≤ L := (norm_snd_le _).trans space
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    refine max_le ((norm_fst_le (spatial p)).trans space)
      ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans space)).mpr ?_)
    intro i
    by_cases hi : i = t
    · rw [hi,ht]
      exact (norm_snd_le _).trans bound
    rcases dirs i hi with h | ⟨j,rfl⟩
    · rw [h]
      exact (norm_fst_le _).trans rest
    · exact (norm_le_pi_norm (spatial p).2.2 j).trans ((norm_snd_le _).trans rest)

end Cusp.Entry

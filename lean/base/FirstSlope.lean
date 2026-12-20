import LevelOpen

/-!
# Persistence of the physical label slope

A nonpositive slope must lie strictly inside the moving central
interval. Minimize the time coordinate over the compact set of failures.
The first such point stays in the central interval at slightly earlier
times, when the improvement on a positive prefix still applies.
-/
namespace Cusp.FromGraph
open Set Filter
open scoped Topology
noncomputable section

theorem slope_persistence {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {a b c : ℝ} {D : ℝ → Ω → ℝ → ℝ} {m M l r : ℝ → ℝ}
    (hD : Continuous (fun z : ℝ × Ω × ℝ => D z.1 z.2.1 z.2.2))
    (hm : Continuous m) (hM : Continuous M) (hl : Continuous l) (hr : Continuous r)
    (hc : 0 < c)
    (order : ∀ t ∈ Icc a b, m t ≤ l t ∧ l t ≤ r t ∧ r t ≤ M t)
    (init : ∀ z p, p ∈ Icc (m a) (M a) → 0 < D a z p)
    (ends : ∀ t ∈ Icc a b, ∀ z p, p ∈ Icc (m t) (l t) ∪ Icc (r t) (M t) → 0 < D t z p)
    (gain : ∀ t ∈ Icc a b,
      (∀ s ∈ Icc a t, ∀ z p, p ∈ Icc (m s) (M s) → 0 < D s z p) →
      ∀ z p, p ∈ Icc (l t) (r t) → c ≤ D t z p) :
    ∀ t ∈ Icc a b, ∀ z p, p ∈ Icc (m t) (M t) → 0 < D t z p := by
  have central (t) (ht : t ∈ Icc a b) (z p) (hp : p ∈ Icc (m t) (M t))
      (hn : D t z p ≤ 0) : p ∈ Ioo (l t) (r t) := by
    have h : p ∉ Icc (m t) (l t) ∪ Icc (r t) (M t) :=
      fun he => not_lt_of_ge hn (ends t ht z p he)
    exact ⟨lt_of_not_ge (fun h' => h (Or.inl ⟨hp.1,h'⟩)),
      lt_of_not_ge (fun h' => h (Or.inr ⟨h',hp.2⟩))⟩
  intro u hu w q hq
  by_contra! bad
  let F := {x : ℝ × Ω × ℝ | x.1 ∈ Icc a b ∧
    x.2.2 ∈ Icc (m x.1) (M x.1) ∧ D x.1 x.2.1 x.2.2 ≤ 0}
  have closed : IsClosed F :=
    (isClosed_Icc.preimage continuous_fst).inter
      (((isClosed_le (hm.comp continuous_fst) continuous_snd.snd).inter
        (isClosed_le continuous_snd.snd (hM.comp continuous_fst))).inter
        (isClosed_le hD continuous_const))
  have times : (Icc a b).Nonempty := ⟨u,hu⟩
  obtain ⟨u₁,_,low⟩ := isCompact_Icc.exists_isMinOn times hm.continuousOn
  obtain ⟨u₂,_,high⟩ := isCompact_Icc.exists_isMaxOn times hM.continuousOn
  have compact : IsCompact F := by
    have k : IsCompact (Icc a b ×ˢ (univ : Set Ω) ×ˢ Icc (m u₁) (M u₂)) :=
      isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc)
    apply k.of_isClosed_subset closed
    rintro x ⟨hx,hy,_⟩
    exact ⟨hx,mem_univ _,(low hx).trans hy.1,hy.2.trans (high hx)⟩
  have ex : F.Nonempty := ⟨(u,w,q),hu,hq,bad⟩
  obtain ⟨⟨t,z,p⟩,hf,first⟩ := compact.exists_isMinOn ex continuous_fst.continuousOn
  change t ∈ Icc a b ∧ p ∈ Icc (m t) (M t) ∧ D t z p ≤ 0 at hf
  obtain ⟨ht,hp,hn⟩ := hf
  obtain ⟨h₁,h₂⟩ := central t ht z p hp hn
  obtain ⟨b₁,_,b₂⟩ := order t ht
  have later : a < t := lt_of_le_of_ne ht.1 (by
    intro he
    apply not_lt_of_ge hn
    rw [he] at init
    exact init z p ⟨b₁.trans h₁.le,h₂.le.trans b₂⟩)
  have hd : Continuous (fun s => D s z p) :=
    hD.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have near : ∀ᶠ s in 𝓝 t, a < s ∧ l s < p ∧ p < r s ∧ D s z p < c := by
    filter_upwards [lt_mem_nhds later,(hl.tendsto t).eventually (gt_mem_nhds h₁),
      (hr.tendsto t).eventually (lt_mem_nhds h₂),
      (hd.tendsto t).eventually (gt_mem_nhds (hn.trans_lt hc))] with s hs h₃ h₄ h₅
    exact ⟨hs,h₃,h₄,h₅⟩
  have left : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  obtain ⟨s,⟨hs,hlp,hrp,hsmall⟩,hst⟩ := ((near.filter_mono nhdsWithin_le_nhds).and left).exists
  refine not_lt_of_ge (gain s ⟨hs.le,hst.le.trans ht.2⟩ ?_ z p ⟨hlp.le,hrp.le⟩) hsmall
  intro τ hτ y v hv
  by_contra! he
  have early : (τ,y,v) ∈ F :=
    ⟨⟨hτ.1,hτ.2.trans (hst.le.trans ht.2)⟩,hv,he⟩
  exact not_lt_of_ge (show t ≤ τ from first early) (hτ.2.trans_lt hst)

end
end Cusp.FromGraph

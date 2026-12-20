import CoreData

/-!
# Persistence in a spectral chart

The projection of the recovered state is continuous throughout the
strip. The full state is known to be continuous only when the projection
belongs to the projected compact set. At the first possible exit, this
membership follows by taking the limit from earlier times. We can then
pass the estimate on the full state to the same point.
-/
namespace Cusp.StripNorm
open Set Filter
open scoped Topology

theorem spectral_persistence {Ω V F : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace F] [T2Space F]
    {K : Set V} {π : V → F} {a b ε : ℝ} {q r : ℝ → Ω → V}
    (hk : IsCompact K) (hp : Continuous π) (hr : Continuous (Function.uncurry r))
    (proj : ∀ t ∈ Icc a b, ∀ z, ContinuousAt (fun x : ℝ × Ω => π (q x.1 x.2)) (t,z))
    (reg : ∀ t ∈ Icc a b, ∀ z, π (q t z) ∈ π '' K → ContinuousAt (Function.uncurry q) (t,z))
    (margin : ∀ t ∈ Icc a b, ∀ z p, ‖p-r t z‖ ≤ ε → p ∈ interior K)
    (init : ∀ z, q a z ∈ interior K)
    (gain : ∀ t ∈ Icc a b, (∀ u ∈ Icc a t, ∀ z, q u z ∈ interior K) →
      ∀ z, ‖q t z-r t z‖ ≤ ε) :
    ∀ t ∈ Icc a b, ∀ z, q t z ∈ interior K := by
  let bad := {x : ℝ × Ω | x.1 ∈ Icc a b ∧ q x.1 x.2 ∉ interior K}
  have closed : IsClosed bad := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨t,z⟩ hx
    by_cases ht : t ∈ Icc a b
    · have here : q t z ∈ interior K := by
        by_contra hn
        exact hx ⟨ht,hn⟩
      have cont := reg t ht z (mem_image_of_mem π (interior_subset here))
      have near : ∀ᶠ y : ℝ × Ω in 𝓝 (t,z), q y.1 y.2 ∈ interior K :=
        cont.eventually (isOpen_interior.mem_nhds here)
      exact near.mono fun _ hy hbad => hbad.2 hy
    · have near : ∀ᶠ y : ℝ × Ω in 𝓝 (t,z), y.1 ∉ Icc a b :=
        (continuous_fst.tendsto (t,z)).eventually (isClosed_Icc.isOpen_compl.mem_nhds ht)
      exact near.mono fun _ hy hbad => hy hbad.1
  have compact : IsCompact bad := by
    have box : IsCompact (Icc a b ×ˢ (univ : Set Ω)) := isCompact_Icc.prod isCompact_univ
    exact box.of_isClosed_subset closed fun _ hx => ⟨hx.1,mem_univ _⟩
  intro v hv w
  by_contra fail
  have occurs : bad.Nonempty := ⟨(v,w),hv,fail⟩
  obtain ⟨⟨t,z⟩,hit,first⟩ := compact.exists_isMinOn occurs continuous_fst.continuousOn
  change t ∈ Icc a b ∧ q t z ∉ interior K at hit
  obtain ⟨ht,out⟩ := hit
  have later : a < t := lt_of_le_of_ne ht.1 (fun h => out (h ▸ init z))
  have earlier (u : ℝ) (hu : u ∈ Ico a t) (y : Ω) : q u y ∈ interior K := by
    by_contra hn
    have hbad : (u,y) ∈ bad := ⟨⟨hu.1,hu.2.le.trans ht.2⟩,hn⟩
    exact not_lt_of_ge (show t ≤ u from first hbad) hu.2
  have along : Tendsto (fun s : ℝ => (s,z)) (𝓝[<] t) (𝓝 (t,z)) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  have projected : π (q t z) ∈ π '' K := by
    refine (hk.image hp).isClosed.mem_of_tendsto ((proj t ht z).tendsto.comp along) ?_
    filter_upwards [Ico_mem_nhdsLT later] with s hs
    exact mem_image_of_mem π (interior_subset (earlier s hs z))
  have limit : Tendsto (fun s => ‖q s z-r s z‖) (𝓝[<] t) (𝓝 ‖q t z-r t z‖) :=
    (((reg t ht z projected).tendsto.comp along).sub ((hr.tendsto (t,z)).comp along)).norm
  refine out (margin t ht z (q t z) (le_of_tendsto limit ?_))
  filter_upwards [Ico_mem_nhdsLT later] with s hs
  exact gain s ⟨hs.1,hs.2.le.trans ht.2⟩
    (fun u hu => earlier u ⟨hu.1,hu.2.trans_lt hs.2⟩) z

end Cusp.StripNorm

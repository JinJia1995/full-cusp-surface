import ConeStrip
import BranchRestart

/-!
# Recover the exterior control from a single regular solution

There is no uniform exterior energy assumption on the original
prefixes. We only require finite energy on each regular slice.
Continuity in the physical Sobolev norm is used for the fixed
auxiliary field on an interval including the right endpoint.
-/
namespace Cusp.StripNorm
open Set Filter Frame Weights Chain Entry FromGraph MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {κ ι E : Type} {D Ω Z : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {l : D →L[ℝ] ℝ}
  {K : Set (Q ι E)} {t₀ T Tmax : ℝ} {r : D → Q ι E} {X : ℝ → Ω → D}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {A : E → E →L[ℝ] E} {U₀ : E} {period : ι → D}
  {d n : ℕ} {m : Measure Z} {W U : D → E}

structure PhysicalRun
    (g : Ico t₀ T → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax)
    (d : ℕ) (K : Set (Q ι E)) (m : Measure Z) (n : ℕ) (W U : D → E) where
  Y : Ico t₀ T → Z → D
  center : Ico t₀ T → Set Z
  base : D → E
  outer : Set E
  domain : Set E
  L : ℝ
  bounded : 0 ≤ L
  compact : IsCompact outer
  safe : Prod.fst '' K ∪ outer ⊆ domain
  smooth : ∀ v z, ContDiffAt ℝ ∞ (g v).U (graphMap e a l (g v).φ (X v z))
  measurable : ∀ v, MeasurableSet (center v)
  finite : ∀ v, m (center v) < ⊤
  volume : ∀ v, m.real (center v) ≤ L
  cover : ∀ v, ∀ z ∈ center v, ∃ p, graphMap e a l (g v).φ (X v p) = Y v z
  original : ∀ v, ContDiff ℝ ∞ (g v).U
  outside : ∀ v, ∀ z ∉ center v, Reg.Related κ n (g v).U U (Y v z)
  profile : ∀ v, ∀ z ∈ center v, ∀ α ∈ Cell.spatialWords t (2*sob d+2),
    ‖mixed e α base (Y v z)‖ ≤ L
  regular : ∀ v, Integrable (fun z =>
    spatialDensity e t (2*sob d+1) (g v).U base (Y v z)) m
  slices : ℝ → Z → D
  range_aux : ∀ s ∈ Icc t₀ Tmax, ∀ z, U (slices s z) ∈ outer
  aux_finite : ∀ s ∈ Icc t₀ Tmax, Integrable (fun z =>
    spatialDensity e t (2*sob d+1) U base (slices s z)) m
  aux_cont : ContinuousOn (fun s => ∫ z, spatialDensity e t (2*sob d+1)
    U base (slices s z) ∂m) (Icc t₀ Tmax)
  chart : ∀ v : Ico t₀ T, slices v = Y v
  past : ∀ v r : Ico t₀ T, (r : ℝ) ≤ (v : ℝ) →
    ∀ z, (g v).U (Y r z) = (g r).U (Y r z)
  clock : D → ℝ
  continuous : Continuous clock
  read : ∀ τ z, clock (slices τ z) = τ
  periodic : ∀ i, Function.Periodic clock (period i)
  solution : ∀ v : Ico t₀ T, CauchyStep e t a y b A period domain slices t₀ v
    (fun z => W (slices t₀ z)) (g v).U
  maximal : ∀ w : ℝ, t₀ ≤ w → w ≤ Tmax → ∀ U : D → E,
    CauchyStep e t a y b A period domain slices t₀ w (fun z => W (slices t₀ z)) U → w ≤ T
  /-- The local solution is based at v. Comparison domains based at v
  must cover a neighborhood of one slice in the common interval. -/
  local_time : ∀ H : Set E, IsCompact H → H ⊆ domain →
    ∀ M : ℝ, 0 ≤ M → ∃ τ : ℝ, 0 < τ ∧ ∀ v : Ico t₀ T,
      (∀ z, (g v).U (Y v z) ∈ H) →
      (∫ z, spatialDensity e t (2*sob d+1) (g v).U base (Y v z) ∂m) ≤ M →
      ∃ U : D → E, ContDiff ℝ ∞ U ∧
        CauchyStep e t a y b A period domain slices v
          (min Tmax ((v : ℝ)+τ)) (fun z => (g v).U (Y v z)) U ∧
        ∃ r : Ico t₀ T, ∃ s : ℝ, (v : ℝ) < s ∧ s < (r : ℝ) ∧
          s < min Tmax ((v : ℝ)+τ) ∧
          ∀ z, ∀ᶠ x in 𝓝 (slices s z), ∃ p : Reg.ConeDomain κ n (g r).U U,
            p.contains x ∧ ∀ i ∈ Icc p.lo p.up, ∃ q Δ, p.o p.a + p.L i = slices v q + Δ ∧
              Function.Periodic (g r).U Δ ∧ Function.Periodic U Δ


variable {g : Ico t₀ T → GraphInterval e t a y b S X r l A U₀ period t₀ Tmax}

set_option maxHeartbeats 2200000 in
theorem PhysicalRun.control (r₁ : PhysicalRun g d K m n W U) (hU : ContDiff ℝ ∞ U)
    (stop : ∀ v, (g v).stop = ↑v) : Nonempty (RestartData g d K m) := by
  obtain ⟨C,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn r₁.aux_cont
  have time (v : Ico t₀ T) : (v : ℝ) ∈ Icc t₀ Tmax := by
    have h := (g v).time
    rw [stop] at h
    exact h
  have eq (v : Ico t₀ T) (z : Z) (hz : z ∉ r₁.center v) :
      (g v).U =ᶠ[𝓝 (r₁.Y v z)] U :=
    (r₁.outside v z hz).germ (r₁.original v) hU
  refine ⟨⟨r₁.Y,r₁.center,r₁.base,r₁.outer,r₁.domain,max r₁.L C,
    r₁.bounded.trans (le_max_left _ _),r₁.compact,r₁.safe,r₁.smooth,r₁.measurable,
    r₁.finite,fun v => (r₁.volume v).trans (le_max_left _ _),r₁.cover,?_,
    fun v z hz α ha => (r₁.profile v z hz α ha).trans (le_max_left _ _),
    r₁.regular,?_,r₁.slices,(fun z => W (r₁.slices t₀ z)),r₁.maximal,?_⟩⟩
  · intro v z hz
    rw [(eq v z hz).eq_of_nhds,← r₁.chart v]
    exact r₁.range_aux _ (time v) z
  · intro v
    let f := fun z => spatialDensity e t (2*sob d+1) U r₁.base (r₁.slices v z)
    have ib : (∫ z, f z ∂m) ≤ C :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using bound v (time v))
    refine le_trans ?_ (ib.trans (le_max_right _ _))
    have sub : (∫ z in (r₁.center v)ᶜ, f z ∂m) ≤ ∫ z, f z ∂m :=
      setIntegral_le_integral (r₁.aux_finite _ (time v))
        (ae_of_all _ (fun _ => spatialDensity_nonneg _ _ _ _ _ _))
    refine le_trans ?_ sub
    apply le_of_eq
    refine integral_congr_ae ((ae_restrict_mem (r₁.measurable v).compl).mono ?_)
    intro z hz
    unfold f
    rw [r₁.chart v]
    unfold spatialDensity
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [(Germ.mixed_eventuallyEq e α (eq v z hz)).eq_of_nhds]
  · intro H hH safe M hM
    obtain ⟨τ,ht,step⟩ := r₁.local_time H hH safe M hM
    refine ⟨τ,ht,?_⟩
    intro v range bound
    obtain ⟨V,sm,sol,r,s,after,before,_,cover⟩ := step v range bound
    have trace (z) : (g r).U (r₁.slices v z) = V (r₁.slices v z) := by
      rw [sol.1 z,r₁.chart v]
      exact r₁.past r v (after.trans before).le z
    have seam (z) : (g r).U =ᶠ[𝓝 (r₁.slices s z)] V :=
      Reg.ConeDomain.on_slice (r₁.original r) sm trace (cover z)
    exact (r₁.solution r).paste sol r₁.continuous r₁.read r₁.periodic v.property.1
      after before seam

end
end Cusp.StripNorm

/-!
# Full strip bounds on shrinking physical cells

The first pair runs from zero to the entrance. The second pair
starts there and covers both collars. The smooth solutions and
the identification of their graphs remain assumptions.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set Strip
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D I : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {ψ : D → ℝ} {l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {U₀ : E} {t₀ Tmax : ℝ} {K W : Set (Q ι E)} {M H : ℝ}
  {n : ℕ} {lo up : Point n} {χ : Icc lo up → ℝ}
  {X : ℝ → Icc lo up → D} {left right : Set (Icc lo up)} {width c : ℝ}
  [Nonempty (Icc lo up)] {d : ℕ}

set_option maxHeartbeats 9000000 in
theorem UniformTest.moving_box
    (box : BoxSetup lo up (graphJ r X) e t a y X r r χ left right t₀ Tmax 0 width)
    (u : UniformTest b S K M H)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hX : Continuous (Function.uncurry X))
    (hχc : Continuous χ) (hcut : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hd : 2 ≤ d) (dim : n+1 = d)
    (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (inside : ∀ s ∈ Icc t₀ Tmax, ∀ z, r (X s z) ∈ interior K)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (href : ∀ τ ∈ Icc t₀ Tmax, ∀ z, Frozen.LabelReference e t a b r ψ (X τ z))
    (hψ : ∀ τ ∈ Icc t₀ Tmax, ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun u => (r u).2.1.2 i)
    (hw : 0 < width) (full : ∀ k, k = box.label ∨ ∃ i, k = box.transverse i)
    (hc : 0 < c)
    (velocity : ∀ s ∈ Icc t₀ Tmax, ∀ z, HasDerivAt (fun τ => X τ z) (e t) s)
    (hplane : ∀ s ∈ Icc t₀ Tmax, ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (π : D →L[ℝ] ℝ) (a₀ : ℝ)
    (hπt : π (e t) = 0) (hπo : ∀ s ∈ Icc t₀ Tmax, π (box.origin s) = 0)
    (hπL : ∀ u, π (box.L u) = u box.label)
    {rχ : ℝ} (hrχ : 0 < rχ)
    (hχ : ∀ z : Icc lo up, |z.val box.label - a₀| ≤ rχ → χ z = 1)
    (edge : ∀ z ∈ left ∪ right, rχ ≤ |z.val box.label - a₀|)
    (hrefreg : ContDiff ℝ ∞ r)
    (upper : ∀ s ∈ Icc t₀ Tmax, ∀ z, (r (X s z)).2.1.1 < 1)
    {tstar : ℝ} (hstar : tstar ∈ Icc t₀ Tmax) (z₀ : Icc lo up)
    (hzero : (r (X tstar z₀)).2.1.1 = 0)
    (hmin : ∀ z, 0 ≤ (r (X tstar z)).2.1.1)
    (hbefore : t₀ < tstar)
    (hpos : ∀ z : Icc lo up, 0 < |z.val box.label - a₀| → 0 < (r (X tstar z)).2.1.1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {x : I → D} {k : ℕ} {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀)
      (pre aux : Reg.Region e t box.origin box.L E k N w.L)
      (first : Reg.MovingRegion pre box.label) (second : Reg.MovingRegion aux box.label)
      (cut : D → ℝ), Reg.Handoff pre aux first t₀ cut →
    ∃ ρ R δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < R ∧ R ≤ 1/2 ∧ 0 < δ ∧
    ∀ (g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax),
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Prepared pre aux box.label cut U₀ u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up box.origin box.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    Reg.Matched w first u₁ v₁ X t₀ univ g.q r g.φ ψ g.U →
    (∀ s ∈ Icc t₀ g.stop,
      Reg.Matched w second u₂ v₂ X s left g.q r g.φ ψ g.U ∧
      Reg.Matched w second u₂ v₂ X s right g.q r g.φ ψ g.U) →
    ∀ τ ∈ Icc t₀ g.stop, g.energy (Cell.cellVolume lo up) d N ψ τ ≤ ξ*R ∧
      g.low d ψ τ ≤ ξ*(ρ/2) ∧ c*(τ-tstar) ≤ ξ*(ρ/2) ∧
      c*(tstar-τ) ≤ leastSpacing (graphJ g.q X) τ + ξ*(ρ/2) ∧
      ∀ z, c ≤ -graphRate e t g.q X τ z ∧ -graphRate e t g.q X τ z ≤ (1+1/20)*c := by
  obtain ⟨N₀,est⟩ := u.stable_box (l := l) (A := A) (U₀ := U₀) box hs hnorm hX hχc
    hcut hd dim p hv inside hta hy href hψ hw full hc velocity hplane hL hR hoff hadj
    π a₀ hπt hπo hπL hrχ hχ edge hrefreg upper hstar z₀ hzero hmin hbefore hpos
  refine ⟨N₀,?_⟩
  intro N hN x k U V Φ Ψ P Q₀ w pre aux first second cut join
  obtain ⟨ρ,R,η,hρ,hρc,hR₀,hR₁,hη,run⟩ := est N hN
  have hsmooth := (href tstar hstar z₀).smooth
  obtain ⟨δ,hδ,inputs⟩ := Reg.cone_inputs w (D₀ := S) (period := box.periodVector)
    (t₀ := t₀) (T := Tmax) (r₀ := r) first second join box.normal
    (fun s z => congrFun (congrFun box.chart s) z) hL hR hsmooth hη
  refine ⟨ρ,R,δ,hρ,hρc,hR₀,hR₁,hδ,?_⟩
  intro g ξ hξ hξ₁ u₁ v₁ u₂ v₂ sol init entry side
  obtain ⟨initial,collars⟩ := inputs ξ hξ hξ₁ U₀ u₁ v₁ u₂ v₂ sol init g entry side
  exact run g ξ hξ hξ₁ initial collars

end
end Cusp.StripNorm

/-!
# First contact with local restart on bounded physical data

Recover the uniform physical bounds required to restart. The reference graph
can lose invertibility in the interior before the actual graph does.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set Strip
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D I : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {ψ : D → ℝ} {l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {U₀ : E} {t₀ Tmax : ℝ} {K W : Set (Q ι E)} {M H : ℝ}
  {n : ℕ} {lo up : Point n} {χ : Icc lo up → ℝ}
  {X : ℝ → Icc lo up → D} {left right : Set (Icc lo up)} {width c : ℝ}
  [Nonempty (Icc lo up)] {d : ℕ}

set_option maxHeartbeats 9500000 in
theorem UniformTest.moving_contact
    (box : BoxSetup lo up (graphJ r X) e t a y X r r χ left right t₀ Tmax 0 width)
    (u : UniformTest b S K M H)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hX : Continuous (Function.uncurry X))
    (hχc : Continuous χ) (hcut : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hd : 2 ≤ d) (dim : n+1 = d)
    (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (inside : ∀ s ∈ Icc t₀ Tmax, ∀ z, r (X s z) ∈ interior K)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (href : ∀ τ ∈ Icc t₀ Tmax, ∀ z, Frozen.LabelReference e t a b r ψ (X τ z))
    (hψ : ∀ τ ∈ Icc t₀ Tmax, ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun u => (r u).2.1.2 i)
    (hw : 0 < width) (full : ∀ k, k = box.label ∨ ∃ i, k = box.transverse i)
    (hc : 0 < c)
    (velocity : ∀ s ∈ Icc t₀ Tmax, ∀ z, HasDerivAt (fun τ => X τ z) (e t) s)
    (hplane : ∀ s ∈ Icc t₀ Tmax, ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (π : D →L[ℝ] ℝ) (a₀ : ℝ)
    (hπt : π (e t) = 0) (hπo : ∀ s ∈ Icc t₀ Tmax, π (box.origin s) = 0)
    (hπL : ∀ u, π (box.L u) = u box.label)
    {rχ : ℝ} (hrχ : 0 < rχ)
    (hχ : ∀ z : Icc lo up, |z.val box.label - a₀| ≤ rχ → χ z = 1)
    (edge : ∀ z ∈ left ∪ right, rχ ≤ |z.val box.label - a₀|)
    (hrefreg : ContDiff ℝ ∞ r)
    (upper : ∀ s ∈ Icc t₀ Tmax, ∀ z, (r (X s z)).2.1.1 < 1)
    {tstar : ℝ} (hstar : tstar ∈ Icc t₀ Tmax) (z₀ : Icc lo up)
    (hzero : (r (X tstar z₀)).2.1.1 = 0)
    (hmin : ∀ z, 0 ≤ (r (X tstar z)).2.1.1)
    (hbefore : t₀ < tstar)
    (hpos : ∀ z : Icc lo up, 0 < |z.val box.label - a₀| → 0 < (r (X tstar z)).2.1.1)
    (past : tstar < Tmax) (hcompact : IsCompact K)
    (dirs : ∀ i, i ≠ t → i = a ∨ ∃ j, y j = i) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {x : I → D} {k : ℕ} {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀)
      (pre aux : Reg.Region e t box.origin box.L E k N w.L)
      (first : Reg.MovingRegion pre box.label) (second : Reg.MovingRegion aux box.label)
      (cut : D → ℝ), Reg.Handoff pre aux first t₀ cut →
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ (T : ℝ) (J : ℝ → Icc lo up → ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Prepared pre aux box.label cut U₀ u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up box.origin box.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    ∀ (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax),
    ∀ {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}, PhysicalRun g d K μ n u₁ u₂ →
    (∀ v, (g v).stop = ↑v) →
    (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q X s = J s) →
    (∀ v, Reg.Matched w first u₁ v₁ X t₀ univ (g v).q r (g v).φ ψ (g v).U ∧
      ∀ s ∈ Icc t₀ (g v).stop,
        Reg.Matched w second u₂ v₂ X s left (g v).q r (g v).φ ψ (g v).U ∧
        Reg.Matched w second u₂ v₂ X s right (g v).q r (g v).φ ψ (g v).U) →
    T < Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
    ∃ G : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      ∃ z, G z = 0 ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s) := by
  obtain ⟨N₀,est⟩ := u.moving_box (I := I) (l := l) (A := A) (U₀ := U₀) box hs hnorm hX hχc
    hcut hd dim p hv inside hta hy href hψ hw full hc velocity hplane hL hR hoff hadj
    π a₀ hπt hπo hπL hrχ hχ edge hrefreg upper hstar z₀ hzero hmin hbefore hpos
  obtain ⟨ε,hε,interior_bound⟩ := restart_radius K hX hrefreg inside
  refine ⟨N₀,?_⟩
  intro N hN x k U V Φ Ψ P Q₀ w pre aux first second cut join
  obtain ⟨ρ,R,δ,hρ,hρc,_,_,hδ,control⟩ := est N hN w pre aux first second cut join
  let σ := min 1 (min (c*(Tmax-tstar)/ρ) (ε/ρ))
  have hσ : 0 < σ := lt_min zero_lt_one
    (lt_min (div_pos (mul_pos hc (sub_pos.mpr past)) hρ) (div_pos hε hρ))
  have hσ₁ : σ ≤ 1 := min_le_left _ _
  have hσρ : σ*ρ ≤ c*(Tmax-tstar) :=
    (le_div_iff₀ hρ).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hσε : σ*ρ ≤ ε :=
    (le_div_iff₀ hρ).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hr := mul_pos hσ hρ
  refine ⟨σ*ρ,σ*δ,hr,(mul_le_of_le_one_left hρ.le hσ₁).trans hρc,mul_pos hσ hδ,?_⟩
  intro T J ξ hT hx hx₁ u₁ v₁ u₂ v₂ sol initial g Z inst μ phys stop agree covered
  obtain ⟨data⟩ := phys.control sol.restart.left.smooth stop
  have room : ξ*(σ*ρ/2) < c*(Tmax-tstar) := by
    have h := mul_le_of_le_one_left (half_pos hr).le hx₁
    linarith only [h,hr,hσρ]
  have hx' : ξ*σ ≤ 1 := (mul_le_of_le_one_right hx hσ₁).trans hx₁
  have hclip : t₀ < min T Tmax := lt_min hT (hbefore.trans past)
  have run (v : Ico t₀ (min T Tmax)) := control (g v) (ξ*σ) (mul_nonneg hx hσ.le) hx'
    u₁ v₁ u₂ v₂ sol (by rw [mul_assoc]; exact initial) (covered v).1 (covered v).2
  have atStop (v : Ico t₀ (min T Tmax)) : (v : ℝ) ∈ Icc t₀ (g v).stop := ⟨v.property.1,(stop v).ge⟩
  have eq : ξ*σ*(ρ/2) = ξ*(σ*ρ/2) := by ring
  have low (v : Ico t₀ (min T Tmax)) : (g v).low d ψ v ≤ ε := by
    have h := (run v v (atStop v)).2.1
    rw [eq] at h
    exact h.trans ((mul_le_of_le_one_left (half_pos hr).le hx₁).trans
      ((half_le_self hr.le).trans hσε))
  have extend := restart_of_gap (J := J) g data hclip hX hrefreg (href tstar hstar z₀).smooth
    hcompact hta dirs interior_bound stop (fun v => agree v v ⟨v.property.1,le_rfl⟩) low
  have path := graph_path (l := l) (A := A) (U₀ := U₀) (y := y) (b := b) (S := S)
    (period := box.periodVector) (r := r) (Tmax := Tmax)
    (J := J) (e := e) (t := t) (a := a) hX velocity hclip hc
    (fun v hv => ⟨g ⟨v,hv⟩,stop ⟨v,hv⟩,agree ⟨v,hv⟩,fun s hs =>
      (run ⟨v,hv⟩ s ⟨hs.1,hs.2.trans (stop ⟨v,hv⟩).ge⟩).2.2.2.2⟩)
  have res := path.time_contact room extend (by
    intro v hv
    let i : Ico t₀ (min T Tmax) := ⟨v,hv⟩
    have hh := (run i v (atStop i)).2.2
    have hμ : leastSpacing (graphJ (g i).q X) v = leastSpacing J v := by
      unfold leastSpacing
      rw [agree i v ⟨hv.1,le_rfl⟩]
    rw [← eq,← hμ]
    exact ⟨hh.1,hh.2.1⟩)
  have late : T < Tmax := (min_lt_iff.mp res.1).resolve_right (lt_irrefl _)
  rw [min_eq_left late.le] at res
  exact res

end
end Cusp.StripNorm

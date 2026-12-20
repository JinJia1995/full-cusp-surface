import RegData

/-!
# Full strip bounds from one initial physical norm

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
theorem UniformTest.single_box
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
      (cut : D → ℝ), Reg.Join pre aux t₀ cut →
    ∃ ρ R δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < R ∧ R ≤ 1/2 ∧ 0 < δ ∧
    ∀ (g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax),
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Branches pre aux t₀ cut u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up box.origin box.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    Reg.Covers w pre u₁ v₁ X box.label t₀ univ (g.q-r) (g.φ-ψ) →
    (∀ s ∈ Icc t₀ g.stop,
      Reg.Covers w aux u₂ v₂ X box.label s left (g.q-r) (g.φ-ψ) ∧
      Reg.Covers w aux u₂ v₂ X box.label s right (g.q-r) (g.φ-ψ)) →
    ∀ τ ∈ Icc t₀ g.stop, g.energy (Cell.cellVolume lo up) d N ψ τ ≤ ξ*R ∧
      g.low d ψ τ ≤ ξ*(ρ/2) ∧ c*(τ-tstar) ≤ ξ*(ρ/2) ∧
      c*(tstar-τ) ≤ leastSpacing (graphJ g.q X) τ + ξ*(ρ/2) ∧
      ∀ z, c ≤ -graphRate e t g.q X τ z ∧ -graphRate e t g.q X τ z ≤ (1+1/20)*c := by
  obtain ⟨N₀,est⟩ := u.stable_box (l := l) (A := A) (U₀ := U₀) box hs hnorm hX hχc
    hcut hd dim p hv inside hta hy href hψ hw full hc velocity hplane hL hR hoff hadj
    π a₀ hπt hπo hπL hrχ hχ edge hrefreg upper hstar z₀ hzero hmin hbefore hpos
  refine ⟨N₀,?_⟩
  intro N hN x k U V Φ Ψ P Q₀ w pre aux cut join
  obtain ⟨ρ,R,η,hρ,hρc,hR₀,hR₁,hη,run⟩ := est N hN
  have hsmooth := (href tstar hstar z₀).smooth
  obtain ⟨δ,hδ,inputs⟩ := Reg.single_inputs w (D₀ := S) (period := box.periodVector)
    (t₀ := t₀) (T := Tmax) (r₀ := r) join box.normal
    (fun s z => congrFun (congrFun box.chart s) z) hL hR hsmooth hη
  refine ⟨ρ,R,δ,hρ,hρc,hR₀,hR₁,hδ,?_⟩
  intro g ξ hξ hξ₁ u₁ v₁ u₂ v₂ sol init entry side
  obtain ⟨initial,collars⟩ := inputs ξ hξ hξ₁ u₁ v₁ u₂ v₂ sol init g entry side
  exact run g ξ hξ hξ₁ initial collars

end
end Cusp.StripNorm

/-!
# First contact from one initial physical norm

The continuation implication is kept explicit. The reference graph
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

set_option maxHeartbeats 5500000 in
theorem UniformTest.single_contact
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
    (past : tstar < Tmax) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {x : I → D} {k : ℕ} {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀)
      (pre aux : Reg.Region e t box.origin box.L E k N w.L)
      (cut : D → ℝ), Reg.Join pre aux t₀ cut →
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ (T : ℝ) (J : ℝ → Icc lo up → ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Branches pre aux t₀ cut u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up box.origin box.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    (∀ v ∈ Ico t₀ T, ∃ g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax,
      g.stop = v ∧ (∀ s ∈ Icc t₀ v, graphJ g.q X s = J s) ∧
      Reg.Covers w pre u₁ v₁ X box.label t₀ univ (g.q-r) (g.φ-ψ) ∧
      ∀ s ∈ Icc t₀ g.stop,
        Reg.Covers w aux u₂ v₂ X box.label s left (g.q-r) (g.φ-ψ) ∧
        Reg.Covers w aux u₂ v₂ X box.label s right (g.q-r) (g.φ-ψ)) →
    ((∃ j : ℝ, 0 < j ∧ ∀ s ∈ Ico t₀ T, j ≤ leastSpacing J s) → Tmax ≤ T) →
    T < Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
    ∃ G : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      ∃ z, G z = 0 ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s) := by
  obtain ⟨N₀,est⟩ := u.box_contact (l := l) (A := A) (U₀ := U₀) box hs hnorm hX hχc
    hcut hd dim p hv inside hta hy href hψ hw full hc velocity hplane hL hR hoff hadj
    π a₀ hπt hπo hπL hrχ hχ edge hrefreg upper hstar z₀ hzero hmin hbefore hpos past
  refine ⟨N₀,?_⟩
  intro N hN x k U V Φ Ψ P Q₀ w pre aux cut join
  obtain ⟨ρ,η,hρ,hρc,hη,run⟩ := est N hN
  have hsmooth := (href tstar hstar z₀).smooth
  obtain ⟨δ,hδ,inputs⟩ := Reg.single_inputs w (D₀ := S) (period := box.periodVector)
    (t₀ := t₀) (T := Tmax) (r₀ := r) join box.normal
    (fun s z => congrFun (congrFun box.chart s) z) hL hR hsmooth hη
  refine ⟨ρ,δ,hρ,hρc,hδ,?_⟩
  intro T J ξ hT hξ hξ₁ u₁ v₁ u₂ v₂ sol init prefixes extend
  refine run T J ξ hT hξ hξ₁ ?_ extend
  intro v hv'
  obtain ⟨g,stop,agree,initial,collars⟩ := prefixes v hv'
  exact ⟨g,stop,agree,inputs ξ hξ hξ₁ u₁ v₁ u₂ v₂ sol init g initial collars⟩

end
end Cusp.StripNorm

import StableBox
import GraphPath
import ClosedHorizon

/-!
# Time and a fixed label at the first loss of spacing

The maximal interval is an input. The regular extensions on its closed
subintervals may differ. Only the spacings must agree. A single reduction
of the data threshold makes the far end of the chart inaccessible.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set Strip
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {ψ : D → ℝ} {l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {U₀ : E} {t₀ Tmax : ℝ} {K W : Set (Q ι E)} {M H : ℝ}
  {n : ℕ} {lo up : Point n} {χ : Icc lo up → ℝ}
  {X : ℝ → Icc lo up → D} {left right : Set (Icc lo up)} {width c : ℝ}
  [Nonempty (Icc lo up)] {d : ℕ}

set_option maxHeartbeats 5500000 in
theorem UniformTest.box_contact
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
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ (T : ℝ) (J : ℝ → Icc lo up → ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 →
    (∀ v ∈ Ico t₀ T, ∃ g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax,
      g.stop = v ∧ (∀ s ∈ Icc t₀ v, graphJ g.q X s = J s) ∧
      ordinary (Cell.cellVolume lo up) N e X (g.q-r) (g.φ-ψ) t₀ ≤ (ξ*δ)^2 ∧
      ∀ s ∈ Icc t₀ g.stop, g.side (Cell.cellVolume lo up) N ψ left right s ≤ (ξ*δ)^2) →
    ((∃ j : ℝ, 0 < j ∧ ∀ s ∈ Ico t₀ T, j ≤ leastSpacing J s) → Tmax ≤ T) →
    T < Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
    ∃ G : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      ∃ z, G z = 0 ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s) := by
  obtain ⟨N₀,est⟩ := u.stable_box (l := l) (A := A) (U₀ := U₀) box hs hnorm hX hχc
    hcut hd dim p hv inside hta hy href hψ hw full hc velocity hplane hL hR hoff hadj
    π a₀ hπt hπo hπL hrχ hχ edge hrefreg upper hstar z₀ hzero hmin hbefore hpos
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨ρ,R,δ,hρ,hρc,_,_,hδ,control⟩ := est N hN
  let σ := min 1 (c*(Tmax-tstar)/ρ)
  have hσ : 0 < σ := lt_min zero_lt_one (div_pos (mul_pos hc (sub_pos.mpr past)) hρ)
  have hσ₁ : σ ≤ 1 := min_le_left _ _
  have hσρ : σ*ρ ≤ c*(Tmax-tstar) := (le_div_iff₀ hρ).mp (min_le_right _ _)
  have hr := mul_pos hσ hρ
  refine ⟨σ*ρ,σ*δ,hr,(mul_le_of_le_one_left hρ.le hσ₁).trans hρc,mul_pos hσ hδ,?_⟩
  intro T J ξ hT hx hx₁ prefixes extend
  have room : ξ*(σ*ρ/2) < c*(Tmax-tstar) := by
    have h := mul_le_of_le_one_left (half_pos hr).le hx₁
    linarith only [h,hr,hσρ]
  have parts (v : ℝ) (hv : v ∈ Ico t₀ T) :
      (∃ g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax,
        g.stop = v ∧ (∀ s ∈ Icc t₀ v, graphJ g.q X s = J s) ∧
          ∀ s ∈ Icc t₀ v, ∀ z, c ≤ -graphRate e t g.q X s z ∧
            -graphRate e t g.q X s z ≤ (1+1/20)*c) ∧
      (c*(v-tstar) ≤ ξ*(σ*ρ/2) ∧ c*(tstar-v) ≤ leastSpacing J v + ξ*(σ*ρ/2)) := by
    obtain ⟨g,stop,agree,hi,side⟩ := prefixes v hv
    have hx' : ξ*σ ≤ 1 := (mul_le_of_le_one_right hx hσ₁).trans hx₁
    have h := control g (ξ*σ) (mul_nonneg hx hσ.le) hx'
      (by rw [mul_assoc]; exact hi) (fun s ht => by rw [mul_assoc]; exact side s ht)
    have ht : v ∈ Icc t₀ g.stop := ⟨hv.1,stop.ge⟩
    have hh := (h v ht).2.2
    have hμ : leastSpacing (graphJ g.q X) v = leastSpacing J v := by
      unfold leastSpacing
      rw [agree v ⟨hv.1,le_rfl⟩]
    have eq : ξ*σ*(ρ/2) = ξ*(σ*ρ/2) := by ring
    refine ⟨⟨g,stop,agree,fun s hs => (h s ⟨hs.1,hs.2.trans stop.ge⟩).2.2.2.2⟩,?_⟩
    rw [← eq,← hμ]
    exact ⟨hh.1,hh.2.1⟩
  have path := graph_path hX velocity hT hc (fun v hv => (parts v hv).1)
  exact path.time_contact room extend (fun v hv => (parts v hv).2)

end
end Cusp.StripNorm

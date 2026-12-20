import Provisional
import GraphRate
import PrefixSmall
import ReferenceRegion
import CellControl
import UniformClosure
import ReferenceCompact

/-!
# Uniform estimates before the choice of a regular graph

All quantities in the hypotheses above the order threshold belong to
the fixed system, cell or reference graph. The two perturbation sizes
below the threshold are ordinary, unweighted integrals. The conclusion
uses the actual least spacing, even on a slice past the reference time.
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

set_option maxHeartbeats 9000000 in
theorem UniformTest.stable_box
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
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ ρ R δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < R ∧ R ≤ 1/2 ∧ 0 < δ ∧
    ∀ (g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax),
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ordinary (Cell.cellVolume lo up) N e X (g.q-r) (g.φ-ψ) t₀ ≤ (ξ*δ)^2 →
    (∀ s ∈ Icc t₀ g.stop, g.side (Cell.cellVolume lo up) N ψ left right s ≤ (ξ*δ)^2) →
    ∀ τ ∈ Icc t₀ g.stop, g.energy (Cell.cellVolume lo up) d N ψ τ ≤ ξ*R ∧
      g.low d ψ τ ≤ ξ*(ρ/2) ∧ c*(τ-tstar) ≤ ξ*(ρ/2) ∧
      c*(tstar-τ) ≤ leastSpacing (graphJ g.q X) τ + ξ*(ρ/2) ∧
      ∀ z, c ≤ -graphRate e t g.q X τ z ∧ -graphRate e t g.q X τ z ≤ (1+1/20)*c := by
  let lab := fun z : Icc lo up => z.val box.label - a₀
  have hπa : π (e a) = 1 := by
    rw [← box.normal, hπL]
    simp
  have hπ (τ : ℝ) (ht : τ ∈ Icc t₀ Tmax) (z : Icc lo up) :
      π (X τ z) - a₀ = lab z := by
    rw [box.chart]
    simp only [map_add,hπo τ ht,hπL,zero_add,lab]
  have hlab : Continuous lab :=
    ((continuous_apply box.label).comp continuous_subtype_val).sub continuous_const
  obtain ⟨r₀,j₀,j,hr₀,hj₀,hj,reg⟩ := reference_region hX hrefreg inside upper hc
    velocity hplane hstar z₀ hzero hbefore hmin lab hlab hpos hrχ edge
  let radius := min r₀ (min p.radius (c/50))
  have hr : 0 < radius := lt_min hr₀ (lt_min p.positive (by positivity))
  have hradius : radius ≤ p.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hrc : radius ≤ c/50 := (min_le_right _ _).trans (min_le_right _ _)
  have here (s : ℝ) (ht : s ∈ Icc t₀ Tmax) (q : D → Q ι E)
      (hp : ∀ z, 0 < (q (X s z)).2.1.1)
      (hq : ∀ z, ‖q (X s z) - r (X s z)‖ ≤ radius) :=
    reg s ht q hp (fun z => (hq z).trans (min_le_left _ _))
  obtain ⟨L,hL₁⟩ := compact_word_bound e 1 hX (t₀ := t₀) (t₁ := Tmax) (f := r)
    (fun _ _ _ => hrefreg.contDiffAt)
  have ref₁ (s : ℝ) (ht : s ∈ Ico t₀ Tmax) (z) (k) :
      ‖directional e k r (X s z)‖ ≤ max 0 L :=
    (hL₁ [k] (by simp) s ⟨ht.1,ht.2.le⟩ z).trans (le_max_right _ _)
  obtain ⟨P,CD,range,_,n₀,choose⟩ := u.order_threshold p.compact hs t a y d
    (add_nonneg hr.le (le_max_left 0 L)) hc
  refine ⟨max n₀ (16 * sob d),?_⟩
  intro N hn
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  have hN : 2 * s₀ d ≤ (N:ℝ) := by
    have hh : (16:ℝ) * (sob d : ℝ) ≤ N := by exact_mod_cast hn₁
    unfold s₀
    linarith only [hh]
  obtain ⟨h₈,horder⟩ := choose N hn₀
  have hψreg := (href t₀ ⟨le_rfl,hstar.1.trans hstar.2⟩ z₀).smooth
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C,hC,hjoin⟩ := box.embedding (F := Q ι E × ℝ) hta hy full hw d dim.le
  obtain ⟨D₀,hD,hgraph⟩ := box.embedding (F := Q ι E) hta hy full hw d dim.le
  obtain ⟨ρ,R,ε₀,ε,hρ,hρ',hR,hR',h₀,hε,control⟩ :=
    box.on_prefixes (l := l) (A := A) (U₀ := U₀) u hs hnorm hX hχc hcut hd hN p hv
      hradius inside hta hy href hψ hj hw range ref₁ hc velocity hplane hj₀ hL hR hoff
      horder hr hrc hadj π a₀ lab hπt hπa hπ hlab hrχ hχ hstar z₀ hzero hmin hpos
      h₈ hψreg here hC hD hjoin hgraph
  let B := Cell.spatialWords t (sob d)
  obtain ⟨δ,hδ,scale⟩ := prefix_small hj hr (mul_nonneg hC (Nat.cast_nonneg B.card)) h₀ hε
  refine ⟨ρ,R,δ,hρ,hρ'.trans hrc,hR,hR',hδ,?_⟩
  intro g ξ hx hx₁ hi side
  obtain ⟨entrance,small,collar⟩ := scale ξ hx hx₁
  have init : g.low d ψ t₀ < radius := by
    have h := g.initial z₀
    exact (entry_envelope (B := B) h₈ (h.graph.sub h.ref) (h.position.sub hψreg) hX
      hC (fun _ hb => (Cell.mem_spatialWords.mp hb).1) (fun γ _ =>
        hjoin _ (join_smooth (h.graph.sub h.ref) (h.position.sub hψreg)) t₀ γ)
      (mul_nonneg hx hδ.le) hi).trans_lt entrance
  have hs₁ : ξ*(ρ/2) < radius := by
    calc
      _ ≤ 1*(ρ/2) := mul_le_mul_of_nonneg_right hx₁ (by positivity)
      _ < radius := by linarith only [hρ,hρ']
  let P' := fun v => g.energy (Cell.cellVolume lo up) d N ψ v ≤ ξ*R ∧
    c*(v-tstar) ≤ ξ*(ρ/2) ∧ c*(tstar-v) ≤ leastSpacing (graphJ g.q X) v + ξ*(ρ/2)
  have step (v : ℝ) (hv : v ∈ Icc t₀ g.stop) (tmp : ∀ s ∈ Icc t₀ v, g.low d ψ s ≤ radius) :
      g.low d ψ v ≤ ξ*(ρ/2) ∧ P' v := by
    have res := control (g.restrict v hv) tmp ξ hx hx₁ (hi.trans small) (fun s ht =>
      (mul_le_mul_of_nonneg_left (side s ⟨ht.1,ht.2.trans hv.2⟩)
        (by positivity : 0 ≤ 1+1/j)).trans collar) v ⟨hv.1,le_rfl⟩
    exact ⟨res.2.1,res.1,res.2.2⟩
  intro τ ht
  obtain ⟨low,energy,bracket⟩ := close_prefix (g.low_continuous d hψreg hX) init hs₁ step τ ht
  have rate := g.compression hψreg hX (low.trans (hs₁.le.trans hrc))
    (hplane τ ⟨ht.1,ht.2.trans g.time.2⟩)
  exact ⟨energy,low,bracket.1,bracket.2,rate⟩

end
end Cusp.StripNorm

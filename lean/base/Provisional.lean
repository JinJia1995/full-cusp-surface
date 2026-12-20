import RegularWindow
import SharedClosure
import GraphInterval
import SpatialWords

/-!
# A common estimate on all provisional intervals

Index the energy argument by the type of all regular graphs which satisfy
the temporary bound. This type is chosen before we fix a solution. If it
is empty, the implication holds with any positive thresholds.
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

variable {N : ℕ} {C D₀ j j₀ radius P CD B₀ : ℝ}

set_option maxHeartbeats 7500000 in
theorem BoxSetup.on_prefixes
    (box : BoxSetup lo up (graphJ r X) e t a y X r r χ left right t₀ Tmax 0 width)
    (u : UniformTest b S K M H)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hX : Continuous (Function.uncurry X))
    (hχc : Continuous χ) (hcut : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K) (hradius : radius ≤ p.radius)
    (inside : ∀ s ∈ Icc t₀ Tmax, ∀ z, r (X s z) ∈ interior K)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (href : ∀ τ ∈ Icc t₀ Tmax, ∀ z, Frozen.LabelReference e t a b r ψ (X τ z))
    (hψ : ∀ τ ∈ Icc t₀ Tmax, ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun u => (r u).2.1.2 i)
    (hj : 0 < j) (hw : 0 < width)
    (range : HighRange b S t a y K (radius + B₀) P CD)
    (ref₁ : ∀ s ∈ Ico t₀ Tmax, ∀ z k, ‖directional e k r (X s z)‖ ≤ B₀)
    (hc : 0 < c)
    (velocity : ∀ s ∈ Icc t₀ Tmax, ∀ z, HasDerivAt (fun τ => X τ z) (e t) s)
    (hplane : ∀ s ∈ Icc t₀ Tmax, ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50)
    (hj₀ : 0 < j₀)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (horder : 6/5 * s₀ d + (2 * localCost ι M H P + CD)/(2*c) + 1 < 3/20 * (N:ℝ))
    (hr : 0 < radius) (hrc : radius ≤ c/50)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (π : D →L[ℝ] ℝ) (a₀ : ℝ) (lab : Icc lo up → ℝ)
    (hπt : π (e t) = 0) (hπa : π (e a) = 1)
    (hπ : ∀ τ ∈ Icc t₀ Tmax, ∀ z, π (X τ z) - a₀ = lab z)
    (hlab : Continuous lab)
    {rχ : ℝ} (hrχ : 0 < rχ) (hχ : ∀ z, |lab z| ≤ rχ → χ z = 1)
    {tstar : ℝ} (hstar : tstar ∈ Icc t₀ Tmax) (z₀ : Icc lo up)
    (hzero : (r (X tstar z₀)).2.1.1 = 0)
    (hmin : ∀ z, 0 ≤ (r (X tstar z)).2.1.1)
    (hpos : ∀ z, 0 < |lab z| → 0 < (r (X tstar z)).2.1.1)
    (hn : 8 * sob d ≤ N) (hψreg : ContDiff ℝ ∞ ψ)
    (here : ∀ s ∈ Icc t₀ Tmax, ∀ q : D → Q ι E, (∀ z, 0 < (q (X s z)).2.1.1) →
      (∀ z, ‖q (X s z) - r (X s z)‖ ≤ radius) →
      (∀ z, q (X s z) ∈ K) ∧ (∀ z, (q (X s z)).2.1.1 ≤ 1) ∧
      (s = t₀ → ∀ z, j₀ ≤ (q (X s z)).2.1.1) ∧
      (∀ z ∈ left ∪ right, j ≤ (q (X s z)).2.1.1))
    (hC : 0 ≤ C) (hD : 0 ≤ D₀)
    (hjoin : ∀ (f : D → Q ι E × ℝ), ContDiff ℝ ∞ f → ∀ s (α : List κ) (z : Icc lo up),
      ‖mixed e α f (X s z)‖ ≤ C * ∑ β ∈ Cell.spatialWords t (sob d),
        Exchange.size (Cell.cellVolume lo up) 1 (fun u => mixed e β (mixed e α f) (X s u)))
    (hgraph : ∀ (f : D → Q ι E), ContDiff ℝ ∞ f → ∀ s (α : List κ) (z : Icc lo up),
      ‖mixed e α f (X s z)‖ ≤ D₀ * ∑ β ∈ Cell.spatialWords t (sob d),
        Exchange.size (Cell.cellVolume lo up) 1 (fun u => mixed e β (mixed e α f) (X s u))) :
    ∃ ρ R ε₀ ε : ℝ, 0 < ρ ∧ ρ ≤ radius ∧ 0 < R ∧ R ≤ 1/2 ∧ 0 < ε₀ ∧ 0 < ε ∧
    ∀ (g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax),
    (∀ s ∈ Icc t₀ g.stop, g.low d ψ s ≤ radius) →
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ordinary (Cell.cellVolume lo up) N e X (g.q-r) (g.φ-ψ) t₀ ≤ (ξ*ε₀)^2 →
    (∀ s ∈ Icc t₀ g.stop, (1+1/j) * g.side (Cell.cellVolume lo up) N ψ left right s ≤ (ξ*ε)^2) →
    ∀ τ ∈ Icc t₀ g.stop, g.energy (Cell.cellVolume lo up) d N ψ τ ≤ ξ*R ∧
      g.low d ψ τ ≤ ξ*(ρ/2) ∧ c*(τ-tstar) ≤ ξ*(ρ/2) ∧
      c*(tstar-τ) ≤ leastSpacing (graphJ g.q X) τ + ξ*(ρ/2) := by
  let Z := {g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax //
    ∀ s ∈ Icc t₀ g.stop, g.low d ψ s ≤ radius}
  by_cases hne : Nonempty Z
  case neg =>
    exact ⟨radius,1/2,1,1,hr,le_rfl,by norm_num,le_rfl,zero_lt_one,zero_lt_one,
      fun g hg => (hne ⟨⟨g,hg⟩⟩).elim⟩
  letI := hne
  have inc (i : Z) {s} (h : s ∈ Icc t₀ i.val.stop) : s ∈ Icc t₀ Tmax :=
    ⟨h.1,h.2.trans i.val.time.2⟩
  have reg (i : Z) (s) (ht : s ∈ Icc t₀ i.val.stop) :=
    here s (inc i ht) i.val.q (fun z => (i.val.eqn s ht z).positive)
      (i.val.close_value hψreg hX (i.property s ht))
  let boxes (i : Z) := box.onInterval i.val j
  have hl (i : Z) (s) (ht : s ∈ Icc t₀ i.val.stop) := (reg i s ht).2.2.2
  obtain ⟨face,cut,hcut',off,law,periodic,seg⟩ := BoxSetup.family_ready boxes
    box.label box.transverse box.profile box.rate (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hw hl
  have w (i : Z) : Window (Cell.cellVolume lo up) (leastSpacing (graphJ i.val.q X))
      (graphJ i.val.q X) d N e t a y X i.val.q r i.val.φ ψ b S (fun _ => 0) χ l
      i.val.U A U₀ (Cell.spatialWords t (sob d)) C t₀ i.val.stop K M H := by
    have h := i.val.initial z₀
    exact regular_window i.val.time.1 hn hX (fun s ht => velocity s (inc i ht))
      hψreg u hχc hcut hnorm hs i.val.eqn (fun s ht => (reg i s ht).1)
      (fun s ht => (reg i s ht).2.1) hC (fun _ hb => (Cell.mem_spatialWords.mp hb).2)
      (fun _ hb => (Cell.mem_spatialWords.mp hb).1)
      (fun s _ γ _ => hjoin _ (join_smooth (h.graph.sub h.ref) (h.position.sub hψreg)) s γ)
  obtain ⟨ρ,R,ε₀,ε,hρ,hρ',hR,hR',h₀,hε,control⟩ := shared_closure w
    (fun i => i.val.time.2) hd hN p hv hradius inside hta hy (fun i => i.val.eqn)
    href hψ hD (fun i s _ α _ => hgraph _
      ((i.val.initial z₀).graph.sub (i.val.initial z₀).ref) s α) hj hw seg range ref₁
    (fun i => i.val.time.1) hc (fun i => graph_motion (i.val.initial z₀).graph hX
      (fun s ht => velocity s (inc i ht))) velocity hplane hj₀
    (fun i => (reg i t₀ ⟨le_rfl,i.val.time.1⟩).2.2.1 rfl) hL hR hoff hl
    cut hcut' off law periodic horder hr hrc hadj π a₀ lab hπt hπa hπ hlab hrχ hχ
    hstar z₀ hzero hmin hpos
  exact ⟨ρ,R,ε₀,ε,hρ,hρ',hR,hR',h₀,hε,fun g hg => control ⟨g,hg⟩⟩

end
end Cusp.StripNorm

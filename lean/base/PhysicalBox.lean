import EntryJacobian
import Germ
import StableBox
import BoxContact

/-!
# Ordinary entrance and collar bounds for a regular graph

The graph compared on a collar can come from a separate regular
extension. Equality near each comparison point transfers every word
of the graph difference to the chosen solution.
-/
namespace Cusp.Entry
open FromGraph Frame Set Chain Strip StripNorm MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {I D : Type*} {ι κ E : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {K N : ℕ} {n : ℕ} {lo up : Point n}
  {u v : I → D → E} {φ ψ : I → D → ℝ} {q r : I → D → Q ι E}


namespace RegularPair

/-- The physical fields and comparison charts may differ from one region
to the next. The energy assumption only involves spatial physical data. -/
def Patch (_w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
    (X : ℝ → Icc lo up → D) (k : Fin (n+1)) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (s : ℝ) (S : Set (Icc lo up)) (F : D → Q ι E) (f : D → ℝ) (ε : ℝ) : Prop :=
  ∃ (U V : D → E) (Φ Ψ : D → ℝ) (Q₁ Q₀ : D → Q ι E),
    (∀ z ∈ S, ∃ i, x i = X s z ∧ u i = U ∧ v i = V ∧ φ i = Φ ∧ ψ i = Ψ ∧
      q i = Q₁ ∧ r i = Q₀) ∧
    (∀ z ∈ S, F =ᶠ[𝓝 (X s z)] (Q₁-Q₀) ∧ f =ᶠ[𝓝 (X s z)] (Φ-Ψ)) ∧
    physicalMass e t N k (o s) L l S Φ U V ≤ ε^2

variable (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
include w

set_option maxHeartbeats 1700000 in
theorem patch_energy
    (low : ∀ α : List κ, α.length ≤ K+1 → t ∉ α → ∀ i,
      ‖mixed e α (u i) (graphMap e a l (φ i) (x i))‖ ≤ w.L)
    (ref : ∀ α : List κ, α.length ≤ N+1 → t ∉ α → ∀ i,
      ‖mixed e α (v i) (graphMap e a l (φ i) (x i))‖ ≤ w.L)
    (X : ℝ → Icc lo up → D) (k : Fin (n+1)) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ s z, X s z = o s + L z.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (S : Set (Icc lo up)) (F : D → Q ι E) (f : D → ℝ) (ε : ℝ),
      MeasurableSet S → w.Patch X k o L s S F f ε →
      (∫ z in S, plain N e X (fun _ => F) (fun _ => f) s z ∂Cell.cellVolume lo up) ≤ C * ε^2 := by
  obtain ⟨C,hC,est⟩ := w.physical_energy low ref X k o L hL hx
  refine ⟨C,hC,?_⟩
  rintro s S F f ε hS ⟨U,V,Φ,Ψ,Q₁,Q₀,cover,agree,small⟩
  refine le_trans ?_ ((est s S U V Φ Ψ Q₁ Q₀ hS cover).trans
    (mul_le_mul_of_nonneg_left small hC))
  apply le_of_eq
  apply setIntegral_congr_fun hS
  intro z hz
  obtain ⟨hF,hf⟩ := agree z hz
  unfold plain
  refine Finset.sum_congr rfl ?_
  intro α _
  rw [(Germ.mixed_eventuallyEq e α hF).eq_of_nhds,
      (Germ.mixed_eventuallyEq e α hf).eq_of_nhds]

variable [DecidableEq ι] [Nonempty (Icc lo up)]
  {B : Q ι E → LocalEnergy.Form E} {period : ι → D} {t₀ T : ℝ}
  {left right : Set (Icc lo up)} {R : D → Q ι E} {Ψ : D → ℝ}

/- The two inequalities are exactly the inputs of UniformTest.stable_box.
The threshold is chosen before the particular graph and its lifetime. -/
set_option maxHeartbeats 2300000 in
theorem physical_inputs
    (low : ∀ α : List κ, α.length ≤ K+1 → t ∉ α → ∀ i,
      ‖mixed e α (u i) (graphMap e a l (φ i) (x i))‖ ≤ w.L)
    (ref : ∀ α : List κ, α.length ≤ N+1 → t ∉ α → ∀ i,
      ‖mixed e α (v i) (graphMap e a l (φ i) (x i))‖ ≤ w.L)
    (X : ℝ → Icc lo up → D) (k : Fin (n+1)) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ s z, X s z = o s + L z.val)
    (hl : MeasurableSet left) (hr : MeasurableSet right)
    (hΨ : ContDiff ℝ ∞ Ψ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (g : GraphInterval e t a y b B X R l A U₀ period t₀ T) (ξ : ℝ),
      w.Patch X k o L t₀ univ (g.q-R) (g.φ-Ψ) (ξ*δ) →
      (∀ s ∈ Icc t₀ g.stop, w.Patch X k o L s left (g.q-R) (g.φ-Ψ) (ξ*δ) ∧
        w.Patch X k o L s right (g.q-R) (g.φ-Ψ) (ξ*δ)) →
      ordinary (Cell.cellVolume lo up) N e X (g.q-R) (g.φ-Ψ) t₀ ≤ (ξ*η)^2 ∧
      ∀ s ∈ Icc t₀ g.stop, g.side (Cell.cellVolume lo up) N Ψ left right s ≤ (ξ*η)^2 := by
  obtain ⟨C,hC,est⟩ := w.patch_energy low ref X k o L hL hx
  have hp : 0 < 1+C := by positivity
  let δ := η/(1+C)
  refine ⟨δ,div_pos hη hp,?_⟩
  intro g ξ entry edge
  have coeff : 2*C ≤ (1+C)^2 := by nlinarith [sq_nonneg C]
  have he : (1+C)*(ξ*δ) = ξ*η := by
    unfold δ
    rw [mul_left_comm, mul_div_cancel₀ _ hp.ne']
  have bound : 2*C*(ξ*δ)^2 ≤ (ξ*η)^2 := by
    refine (mul_le_mul_of_nonneg_right coeff (sq_nonneg _)).trans_eq ?_
    rw [← mul_pow, he]
  constructor
  · have pt := g.initial (Classical.arbitrary (Icc lo up))
    have hX : Continuous (X t₀) := by
      rw [show X t₀ = _ from funext (hx t₀)]
      exact continuous_const.add (L.continuous.comp continuous_subtype_val)
    have h := est _ _ _ _ _ MeasurableSet.univ entry
    rw [setIntegral_univ] at h
    rw [ordinary_eq_plain (u := g.q-R) (f := g.φ-Ψ) (pt.graph.sub pt.ref) (pt.position.sub hΨ) hX]
    exact h.trans ((mul_le_mul_of_nonneg_right (by linarith : C ≤ 2*C) (sq_nonneg _)).trans bound)
  · intro s hs
    obtain ⟨h₁,h₂⟩ := edge s hs
    unfold GraphInterval.side
    refine (add_le_add (est _ _ _ _ _ hl h₁) (est _ _ _ _ _ hr h₂)).trans ?_
    rw [← add_mul, ← two_mul]
    exact bound

end RegularPair
end
end Cusp.Entry

/-!
# Full strip estimates with smallness measured in physical space

Fix the system and reference box. After the differentiation order is
chosen, fix the regular comparison family. The same physical threshold
works for all closed graphs covered by that family.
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
theorem UniformTest.physical_box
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
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀),
      (∀ α : List κ, α.length ≤ k+1 → t ∉ α → ∀ i,
        ‖mixed e α (U i) (FromGraph.graphMap e a l (Φ i) (x i))‖ ≤ w.L) →
      (∀ α : List κ, α.length ≤ N+1 → t ∉ α → ∀ i,
        ‖mixed e α (V i) (FromGraph.graphMap e a l (Φ i) (x i))‖ ≤ w.L) →
    ∃ ρ R δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < R ∧ R ≤ 1/2 ∧ 0 < δ ∧
    ∀ (g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax),
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    w.Patch X box.label box.origin box.L t₀ univ (g.q-r) (g.φ-ψ) (ξ*δ) →
    (∀ s ∈ Icc t₀ g.stop,
      w.Patch X box.label box.origin box.L s left (g.q-r) (g.φ-ψ) (ξ*δ) ∧
      w.Patch X box.label box.origin box.L s right (g.q-r) (g.φ-ψ) (ξ*δ)) →
    ∀ τ ∈ Icc t₀ g.stop, g.energy (Cell.cellVolume lo up) d N ψ τ ≤ ξ*R ∧
      g.low d ψ τ ≤ ξ*(ρ/2) ∧ c*(τ-tstar) ≤ ξ*(ρ/2) ∧
      c*(tstar-τ) ≤ leastSpacing (graphJ g.q X) τ + ξ*(ρ/2) ∧
      ∀ z, c ≤ -graphRate e t g.q X τ z ∧ -graphRate e t g.q X τ z ≤ (1+1/20)*c := by
  obtain ⟨N₀,est⟩ := u.stable_box (l := l) (A := A) (U₀ := U₀) box hs hnorm hX hχc
    hcut hd dim p hv inside hta hy href hψ hw full hc velocity hplane hL hR hoff hadj
    π a₀ hπt hπo hπL hrχ hχ edge hrefreg upper hstar z₀ hzero hmin hbefore hpos
  refine ⟨N₀,?_⟩
  intro N hN x k U V Φ Ψ P Q₀ w low ref
  obtain ⟨ρ,R,η,hρ,hρc,hR₀,hR₁,hη,run⟩ := est N hN
  have hsmooth := (href tstar hstar z₀).smooth
  obtain ⟨δ,hδ,inputs⟩ := w.physical_inputs (B := S) (period := box.periodVector)
    (t₀ := t₀) (T := Tmax) (R := r) low ref X box.label box.origin box.L box.normal
    (fun s z => congrFun (congrFun box.chart s) z) hL hR hsmooth hη
  refine ⟨ρ,R,δ,hρ,hρc,hR₀,hR₁,hδ,?_⟩
  intro g ξ hξ hξ₁ entry side
  obtain ⟨initial,collars⟩ := inputs g ξ entry side
  exact run g ξ hξ hξ₁ initial collars

end
end Cusp.StripNorm

/-!
# First contact under the same regular comparison and continuation assumptions

Only the entrance and the two collars are compared in physical space.
The reference graph can be singular in the interior of later slices.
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
theorem UniformTest.physical_contact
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
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀),
      (∀ α : List κ, α.length ≤ k+1 → t ∉ α → ∀ i,
        ‖mixed e α (U i) (FromGraph.graphMap e a l (Φ i) (x i))‖ ≤ w.L) →
      (∀ α : List κ, α.length ≤ N+1 → t ∉ α → ∀ i,
        ‖mixed e α (V i) (FromGraph.graphMap e a l (Φ i) (x i))‖ ≤ w.L) →
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ (T : ℝ) (J : ℝ → Icc lo up → ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 →
    (∀ v ∈ Ico t₀ T, ∃ g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax,
      g.stop = v ∧ (∀ s ∈ Icc t₀ v, graphJ g.q X s = J s) ∧
      w.Patch X box.label box.origin box.L t₀ univ (g.q-r) (g.φ-ψ) (ξ*δ) ∧
      ∀ s ∈ Icc t₀ g.stop,
        w.Patch X box.label box.origin box.L s left (g.q-r) (g.φ-ψ) (ξ*δ) ∧
        w.Patch X box.label box.origin box.L s right (g.q-r) (g.φ-ψ) (ξ*δ)) →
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
  intro N hN x k U V Φ Ψ P Q₀ w low ref
  obtain ⟨ρ,η,hρ,hρc,hη,run⟩ := est N hN
  have hsmooth := (href tstar hstar z₀).smooth
  obtain ⟨δ,hδ,inputs⟩ := w.physical_inputs (B := S) (period := box.periodVector)
    (t₀ := t₀) (T := Tmax) (R := r) low ref X box.label box.origin box.L box.normal
    (fun s z => congrFun (congrFun box.chart s) z) hL hR hsmooth hη
  refine ⟨ρ,δ,hρ,hρc,hδ,?_⟩
  intro T J ξ hT hξ hξ₁ prefixes extend
  refine run T J ξ hT hξ hξ₁ ?_ extend
  intro v hv'
  obtain ⟨g,stop,agree,initial,collars⟩ := prefixes v hv'
  exact ⟨g,stop,agree,inputs g ξ initial collars⟩

end
end Cusp.StripNorm

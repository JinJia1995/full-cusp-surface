import RegComparison
import RegRestrict

/-!
# From comparison data on initial slices to the two ordinary bounds

The entrance and each collar are allowed their own larger physical
cell, their own pair of solutions and their own initial time. All
constants are chosen before the actual graphs.
-/
namespace Cusp.Reg
open Entry FromGraph Frame StripNorm Strip Chain Set MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {D I : Type*} {κ E ι : Type} [DecidableEq κ] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {e : κ → D} {t a : κ}
  {o : ℝ → D} {L : Point n →L[ℝ] D}
  {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {u v : I → D → E} {φ ψ : I → D → ℝ} {q r : I → D → Q ι E}

/-- Fixed physical slab and bounds for its reference branch. -/
structure Region (e : κ → D) (t : κ) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (K N : ℕ) (M : ℝ) where
  lo : Point n
  up : Point n
  start : ℝ
  stop : ℝ
  gap : ℝ
  pos : 0 < gap
  times : start ≤ stop
  dir : Fin (n+1) → κ
  C : Fin (n+1) → E → E →L[ℝ] E
  B : E → LocalEnergy.Form E
  F : Fin (n+1) → E → LocalEnergy.Form E
  sys : System e t dir C B F K N
  size : sys.L ≤ M
  chart : CellData lo up e t dir o L
  order : K + Weights.sob (n+1) ≤ N

variable (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
  {X : ℝ → Icc lo up → D} {k : Fin (n+1)}

/-- The only small energy in this assumption is at the initial time
of the physical slab. The inclusion is for the actual comparison chart. -/
def InitialPatch (R : Region e t o L E K N w.L)
    (X : ℝ → Icc lo up → D) (k : Fin (n+1)) (τ : ℝ) (S : Set (Icc lo up))
    (G : D → Q ι E) (g : D → ℝ) (ε : ℝ) : Prop :=
  τ ∈ Icc R.start R.stop ∧
  ∃ (U V : D → E) (Φ Ψ : D → ℝ) (Q₁ Q₀ : D → Q ι E),
    (∀ z ∈ S, ∃ i, x i = X τ z ∧ u i = U ∧ v i = V ∧ φ i = Φ ∧ ψ i = Ψ ∧
      q i = Q₁ ∧ r i = Q₀) ∧
    (∀ z ∈ S, G =ᶠ[𝓝 (X τ z)] (Q₁-Q₀) ∧ g =ᶠ[𝓝 (X τ z)] (Φ-Ψ)) ∧
    sliceMap k (o τ) L l Φ '' (Subtype.val '' S) ⊆ Icc R.lo R.up ∧
    R.sys.Regular R.lo R.up o L R.start R.stop R.gap U V ∧
    mass e t N R.lo R.up o L U V R.start ≤ ε^2

theorem shrink_small {G ε η : ℝ} (hG : 0 < G) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ d : ℝ, 0 ≤ ξ → ξ ≤ 1 → 0 ≤ d → d ≤ δ →
      (ξ*d)^2 ≤ ε ∧ G * (ξ*d)^2 ≤ (ξ*η)^2 := by
  let δ := min (Real.sqrt ε) (η / Real.sqrt G)
  have pos : 0 < δ := lt_min (Real.sqrt_pos.2 hε) (div_pos hη (Real.sqrt_pos.2 hG))
  refine ⟨δ,pos,?_⟩
  intro ξ d hξ hξ' hd hd'
  have he : ξ*d ≤ Real.sqrt ε :=
    (mul_le_of_le_one_left hd hξ').trans (hd'.trans (min_le_left _ _))
  have hg := (le_div_iff₀ (Real.sqrt_pos.2 hG)).mp (hd'.trans (min_le_right _ _))
  constructor
  · exact (pow_le_pow_left₀ (mul_nonneg hξ hd) he 2).trans_eq (Real.sq_sqrt hε.le)
  · have q : Real.sqrt G * (ξ*d) ≤ ξ*η := by
      rw [mul_left_comm, mul_comm (Real.sqrt G)]
      exact mul_le_mul_of_nonneg_left hg hξ
    have sq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hξ hd)) q 2
    rwa [mul_pow,Real.sq_sqrt hG.le] at sq

variable [CompleteSpace E]

set_option maxHeartbeats 2100000 in
theorem reach_patch (R : Region e t o L E K N w.L)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ τ z, X τ z = o τ + L z.val)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ d : ℝ, 0 ≤ ξ → ξ ≤ 1 → 0 ≤ d → d ≤ δ →
    ∀ τ S G g, InitialPatch w R X k τ S G g (ξ*d) →
      w.restrict.Patch X k o L τ S G g (ξ*η) := by
  obtain ⟨H,ε,hH,hε,bound⟩ := R.sys.comparison R.chart R.order R.times R.pos
  obtain ⟨δ,hδ,size⟩ := shrink_small hH hε hη
  refine ⟨δ,hδ,?_⟩
  rintro ξ d hξ hξ' hd hd' τ S G g ⟨hτ,U,V,Φ,Ψ,Q₁,Q₀,cover,agree,inside,sol,init⟩
  obtain ⟨small,final⟩ := size ξ d hξ hξ' hd hd'
  obtain ⟨growth,good⟩ := bound U V sol (init.trans small) τ hτ
  refine ⟨U,V,Φ,Ψ,Q₁,Q₀,?_,agree,?_⟩
  · intro z hz
    obtain ⟨i,hi,hu,hv,hφ,hψ,hq,hr⟩ := cover z hz
    let p : Icc R.lo R.up := ⟨sliceMap k (o τ) L l Φ z.val,
      inside (mem_image_of_mem _ (mem_image_of_mem _ hz))⟩
    have loc : liftCell R.lo R.up o L τ p = graphMap e a l (φ i) (x i) := by
      rw [hi,hφ,hx]
      exact slice_graph hL z.val
    have atp := good p
    have safe : w.Safe i := by
      constructor
      · intro α ha ht
        rw [← loc,hu]
        exact (atp.low α ha ht).trans R.size
      · intro α ha ht
        rw [← loc,hv]
        exact (atp.ref α (by omega) ht).trans R.size
    exact ⟨⟨i,safe⟩,hi,hu,hv,hφ,hψ,hq,hr⟩
  · exact (mass_subset sol.hu sol.hv inside).trans
      (growth.trans ((mul_le_mul_of_nonneg_left init hH.le).trans final))

variable [DecidableEq ι] [Nonempty (Icc lo up)]
  {D₀ : Q ι E → LocalEnergy.Form E} {period : ι → D} {t₀ T : ℝ}
  {left right : Set (Icc lo up)} {r₀ : D → Q ι E} {Ψ : D → ℝ}

set_option maxHeartbeats 2200000 in
theorem initial_inputs (pre west east : Region e t o L E K N w.L)
    (hL : L (Pi.single k 1) = e a) (hx : ∀ τ z, X τ z = o τ + L z.val)
    (hl : MeasurableSet left) (hr : MeasurableSet right)
    (hΨ : ContDiff ℝ ∞ Ψ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (g : GraphInterval e t a y b D₀ X r₀ l A U₀ period t₀ T) (ξ : ℝ),
      0 ≤ ξ → ξ ≤ 1 →
      InitialPatch w pre X k t₀ univ (g.q-r₀) (g.φ-Ψ) (ξ*δ) →
      (∀ τ ∈ Icc t₀ g.stop, InitialPatch w west X k τ left (g.q-r₀) (g.φ-Ψ) (ξ*δ) ∧
        InitialPatch w east X k τ right (g.q-r₀) (g.φ-Ψ) (ξ*δ)) →
      ordinary (Cell.cellVolume lo up) N e X (g.q-r₀) (g.φ-Ψ) t₀ ≤ (ξ*η)^2 ∧
      ∀ τ ∈ Icc t₀ g.stop, g.side (Cell.cellVolume lo up) N Ψ left right τ ≤ (ξ*η)^2 := by
  obtain ⟨θ,hθ,est⟩ := w.restrict.physical_inputs (B := D₀) (period := period)
    (t₀ := t₀) (T := T) (R := r₀) (fun α ha ht i => i.property.1 α ha ht)
    (fun α ha ht i => i.property.2 α ha ht) X k o L hL hx hl hr hΨ hη
  obtain ⟨d₀,h₀,p₀⟩ := reach_patch w pre hL hx hθ
  obtain ⟨d₁,h₁,p₁⟩ := reach_patch w west hL hx hθ
  obtain ⟨d₂,h₂,p₂⟩ := reach_patch w east hL hx hθ
  let δ := min d₀ (min d₁ d₂)
  have hδ : 0 < δ := lt_min h₀ (lt_min h₁ h₂)
  refine ⟨δ,hδ,?_⟩
  intro g ξ hξ hξ' start edges
  refine est g ξ (p₀ ξ δ hξ hξ' hδ.le (min_le_left _ _) _ _ _ _ start) ?_
  intro τ hτ
  obtain ⟨lft,rgt⟩ := edges τ hτ
  exact ⟨p₁ ξ δ hξ hξ' hδ.le ((min_le_right _ _).trans (min_le_left _ _)) _ _ _ _ lft,
    p₂ ξ δ hξ hξ' hδ.le ((min_le_right _ _).trans (min_le_right _ _)) _ _ _ _ rgt⟩

end
end Cusp.Reg

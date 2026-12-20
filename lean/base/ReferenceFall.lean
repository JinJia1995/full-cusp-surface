import JointEnergy
import TopBalance
import LabelReference

/-!
# The falling spacing from the reference time derivative

Inside a temporary interval the envelope controls one time derivative
of the graph difference. Project onto the spacing component, retaining
the factor c/50 on both sides of the reference inequality.
-/
namespace Cusp.StripNorm.Window
open MeasureTheory Slice Weights Chain Frame Set
open scoped ContDiff Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Normal.Symbols ι E} {K : Set (Q ι E)} {c : ℝ}
  {κ D : Type*} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {e : κ → D} {t a : κ} {y : ι → κ}
  {q r : D → Q ι E} {φ ψ η : D → ℝ} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {d N : ℕ}
  {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  {m : Measure Ω} {X : ℝ → Ω → D} {χ : Ω → ℝ} {J Jt : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
  {B : Finset (List κ)} {C t₀ t₁ M H : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

omit [Fintype κ] [DecidableEq κ] [CompactSpace Ω] [Nonempty Ω] in
theorem reference_rate_eq
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (href : ∀ s ∈ Icc t₀ t₁, ∀ z, Frozen.LabelReference e t a b r ψ (X s z))
    (s : ℝ) (hs : s ∈ Icc t₀ t₁) (z : Ω) :
    (mixed e [t] r (X s z)).2.1.1 =
      (b.model (r (X s z))).L (b.coeff (r (X s z))).R := by
  have hp := (w.physical s hs z).plane
  have hψ := href s hs z
  let P := (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E)
  have hk : (G ι E (mixed e [a] r (X s z))).2 = 0 :=
    (FromGraph.ChartData.projection_zero e a w.ref P (hp.mono fun _ hz => hz.2)).self_of_nhds
  exact Frozen.label_plane_time w.ref (w.test.regular _ (there s hs z))
    (hp.mono fun _ hz => hz.1) hk hψ.smooth hψ.phi_a hψ.eq.phi_t hψ.state_a.self_of_nhds

theorem spacing_rate_difference (motion : Spacing.Slab J Jt μ t₀ t₁)
    {τ r₀ : ℝ} (ht : τ ∈ Ico t₀ t₁)
    (henv : envelope d e (join (q-r) (φ-ψ)) X τ ≤ r₀) (z : Ω) :
    |Jt τ z - (mixed e [t] r (X τ z)).2.1.1| ≤ r₀ := by
  have ht' : t₁ ∈ Icc t₀ t₁ := ⟨ht.1.trans ht.2.le,le_rfl⟩
  have rate := (w.patch ht').spacing_rate ht z (fun s hs => w.spacing s hs z)
    (motion.deriv τ ht z)
  have hn : [t].length < 7 * sob d := by unfold sob; simp only [List.length_cons,List.length_nil]; omega
  have hu := w.slab.low_iff.mp henv [t] hn z
  rw [join_mixed e [t] w.slab.field w.slab.position, mixed_sub e [t] w.graph w.ref,
    Pi.sub_apply] at hu
  let v := mixed e [t] q (X τ z) - mixed e [t] r (X τ z)
  have hv : ‖v‖ ≤ r₀ := (norm_fst_le _).trans hu
  have hs : (mixed e [t] q (X τ z)).2.1.1 = Jt τ z := by
    let P := (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp (G ι E)
    change mixed e [t] (P ∘ q) (X τ z) = _ at rate
    rw [ValuePair.project e [t] w.graph P] at rate
    exact rate
  rw [← hs, ← Real.norm_eq_abs]
  exact (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv))

theorem reference_fall (_hc : 0 < c) (motion : Spacing.Slab J Jt μ t₀ t₁)
    (hplane : ∀ τ ∈ Ico t₀ t₁, ∀ z, let D := (mixed e [t] r (X τ z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50) :
    ∀ τ ∈ Ico t₀ t₁, envelope d e (join (q-r) (φ-ψ)) X τ ≤ c/50 →
      ∀ z, Jt τ z ≤ -c ∧ -Jt τ z ≤ (1+1/20)*c := by
  intro τ ht henv z
  have h := abs_le.mp (w.spacing_rate_difference motion ht henv z)
  obtain ⟨h₁,h₂⟩ := hplane τ ht z
  constructor
  · linarith only [h.2,h₁]
  · linarith only [h.1,h₂]

end Cusp.StripNorm.Window

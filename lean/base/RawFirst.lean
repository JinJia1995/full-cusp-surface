import RawSpatial
import RawTime
import RawHits
import ZBounds

/-!
# A single derivative on the principal coefficients

Only the normal state entries need the solved equation. Every other
state entry has a spacing factor. Its spatial derivative therefore
retains a square root of the spacing. Geometry uses the weight of the
shifted word, and its time coefficient is constant.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Frame Chain Composition
open scoped ContDiff

variable {κ D E ι T Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Frozen

/-- Only differentiability at the point is needed for the product rule.
The two summands are bounded respectively by B²ρ and Bρ. -/
theorem spacing_product (e : κ → D) (i : κ) {u v : D → ℝ} {x : D} {B ρ : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hB : 0 ≤ B) (h0 : 0 ≤ u x) (hle : u x ≤ ρ)
    (hd : ‖Commutator.directional e i u x‖ ≤ B * ρ)
    (hb : ‖v x‖ ≤ B) (he : ‖Commutator.directional e i v x‖ ≤ B) :
    ‖Commutator.directional e i (u * v) x‖ ≤ (B * B + B) * ρ := by
  have hr := h0.trans hle
  have eq : Commutator.directional e i (u * v) x =
      Commutator.directional e i u x * v x + u x * Commutator.directional e i v x := by
    unfold Commutator.directional
    change fderiv ℝ (fun z => u z * v z) x (e i) = _
    rw [fderiv_mul hu hv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg h0]
  exact (add_le_add (mul_le_mul hd hb (norm_nonneg _) (mul_nonneg hB hr))
    (mul_le_mul hle he (norm_nonneg _) hr)).trans_eq (by ring)

variable [Fintype ι] {e : κ → D} {X : T → Ω → D} {q r : T → D → Q ι E}
  {K : Set (Q ι E)}

/-- Take a common bound over the finite family of entries and derivative
directions. The same argument applies to the entries at unit spacing. -/
theorem family_bound [Fintype κ] {τ : Type*} [Fintype τ] (F : τ → Q ι E → ℝ)
    (hk : IsCompact K) (hs : ∀ j z, z ∈ K → ContDiffAt ℝ ∞ (F j) z)
    (hq : ∀ s, ContDiff ℝ ∞ (q s)) (here : ∀ s z, q s (X s z) ∈ K)
    {C : ℝ} (hd : ∀ i s z, ‖mixed e [i] (q s) (X s z)‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j i s z, ‖F j (q s (X s z))‖ ≤ B ∧
      ‖Commutator.directional e i (F j ∘ q s) (X s z)‖ ≤ B := by
  have h (w : τ × κ) := ZLoss.entry_bound (e := e) (F w.1) w.2 hk (hs w.1)
    hq here (le_max_left 0 C) (fun s z => (hd w.2 s z).trans (le_max_right _ _))
  choose A ha hw using h
  refine ⟨∑ w, A w, Finset.sum_nonneg (fun w _ => ha w), ?_⟩
  intro j i s z
  have hle := Finset.single_le_sum (f := A) (fun w _ => ha w) (Finset.mem_univ (j,i))
  exact ⟨(hw (j,i) s z).1.trans hle, (hw (j,i) s z).2.trans hle⟩

variable [Fintype κ] [DecidableEq κ] [DecidableEq ι] [FiniteDimensional ℝ E]
  [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E} {P : Family T Ω} {d N : ℕ}
  {C B B' : ℝ} {α : List κ}

set_option maxHeartbeats 600000 in
theorem first_of_bounds (h : Composition.Data m P d N e t X q r K C)
    (hb : ∀ z ∈ K, b.RegularAt z) (Λ : Output ι E →L[ℝ] ℝ)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t) (hB : 0 ≤ B) (hB' : B * B + B ≤ B')
    (je : ∀ s z, (q s (X s z)).2.1.1 = P.J s z)
    (jd : ∀ i s z, ‖SpatialHits.Jhit e i (q s) (X s z)‖ ≤ B * factor P t i s z)
    (he : ∀ k i s z, ‖Commutator.directional e i (entry b t a y Λ k ∘ q s) (X s z)‖ ≤ B)
    (hf : ∀ l k i s z, ‖spatialBase b t a y Λ l k (q s (X s z))‖ ≤ B ∧
      ‖Commutator.directional e i (spatialBase b t a y Λ l k ∘ q s) (X s z)‖ ≤ B)
    (hg : ∀ l k, Shifted m P d e t l X q r α (grow ι E k))
    (hh : ∀ k, Recovered m P d e t a X q r α (hrow ι E k)) :
    First m P d e t X q r Prod.fst α (entry b t a y Λ) component B' := by
  have hle : B ≤ B' := (le_add_of_nonneg_left (mul_self_nonneg B)).trans hB'
  rintro ⟨l,k | k⟩ i hi _
  · by_cases hl : l = a
    · subst l
      exact Or.inr ⟨fun s z => (he (a,.inl k) i s z).trans hle, Or.inr (hh k i hi)⟩
    left
    intro s z
    let J := fun u => (q s u).2.1.1
    let F := spatialBase b t a y Λ l k
    have eq : entry b t a y Λ (l,.inl k) ∘ q s = J * (F ∘ q s) :=
      funext fun u => spatial_entry b t a y Λ l k hl (q s u)
    have hJ : DifferentiableAt ℝ J (X s z) :=
      ((contDiff_infty_iff_fderiv.mp (h.state s)).1 _).snd.fst.fst
    have hF : DifferentiableAt ℝ (F ∘ q s) (X s z) :=
      ((spatialBase_smooth t a y Λ l k (hb _ (h.here s z))).differentiableAt
        (by simp)).comp _ ((contDiff_infty_iff_fderiv.mp (h.state s)).1 _)
    obtain ⟨h0,h1⟩ := spacing_factor P t i s z
    have heq : J (X s z) = P.J s z := je s z
    rw [eq]
    exact (spacing_product e i hJ hF hB (h0.trans_eq heq.symm) (heq.trans_le h1)
      (jd i s z) (hf l k i s z).1 (hf l k i s z).2).trans
        (mul_le_mul_of_nonneg_right hB' (h0.trans h1))
  · by_cases hl : l = t
    · subst l
      left
      intro s z
      rw [time_entry_G e i t a y b Λ (q s) hta hy, norm_zero]
      have h0 := spacing_factor P t i s z
      exact mul_nonneg (hB.trans hle) (h0.1.trans h0.2)
    exact Or.inr ⟨fun s z => (he (l,.inr k) i s z).trans hle, Or.inl (hg l k i hi)⟩

end Frozen

namespace Setup
open Frozen
variable [Fintype ι] [DecidableEq κ] [Fintype κ]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : κ → D}
  {t a : κ} {y : ι → κ} {X : T → Ω → D} {q r : T → D → Q ι E}
  {f φ ψ : T → D → ℝ} {K U : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ : ℝ}

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem raw_spacing (h : Setup m P d N e t X q r f K B L C D₀) {R M : ℝ}
    (hj : ∀ i, i ≠ t → ∀ s z, |SpatialHits.Jhit e i (q s) (X s z)| ≤ R * Real.sqrt (P.J s z))
    (hr : R ≤ M) (hm : L + C ≤ M) (i : κ) (s : T) (z : Ω) :
    ‖SpatialHits.Jhit e i (q s) (X s z)‖ ≤ M * factor P t i s z := by
  by_cases hi : i = t
  · rw [factor, if_pos hi, mul_one]
    have hd := ((contDiff_infty_iff_fderiv.mp (h.field s)).1 (X s z)).hasFDerivAt.snd.fst.fst
    change ‖fderiv ℝ (fun u => (q s u).2.1.1) (X s z) (e i)‖ ≤ M
    rw [hd.fderiv]
    let w := mixed e [i] (q s) (X s z)
    exact (norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans
      ((norm_snd_le w).trans ((h.gradient i s z).trans hm)))
  · rw [Real.norm_eq_abs, factor, if_neg hi]
    exact (hj i hi s z).trans (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _))

variable [DecidableEq ι] [FiniteDimensional ℝ E] {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {r₀ : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}

set_option maxHeartbeats 800000 in
/-- The only extra derivative bound is the spatial square root bound.
The coefficient family, graph derivatives and normal recovery estimates
all come from the same setup. Any larger constant is also admissible. -/
theorem raw_first (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K U) (hφ : ∀ s, ContDiff ℝ ∞ (φ s))
    (hc : ∀ s z, FromGraph.ChartData e t a y b (q s) (r s) (φ s) l (r₀ s) A U₀ (X s z))
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t) (hL : L ≤ p.radius) (Λ : Output ι E →L[ℝ] ℝ)
    {R : ℝ} (hj : ∀ i, i ≠ t → ∀ s z,
      |SpatialHits.Jhit e i (q s) (X s z)| ≤ R * Real.sqrt (P.J s z)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ M' ≥ M, ∀ α : List κ, α.length = N →
      First m P d e t X q r Prod.fst α (entry b t a y Λ) component M' := by
  have hs (z : Q ι E) (hz : z ∈ K) := p.smooth z (p.inside hz)
  obtain ⟨V,hV,hv⟩ := family_bound (entry b t a y Λ) p.compact
    (fun k z hz => entry_smooth t a y Λ k (hs z hz)) h.field h.here h.gradient
  obtain ⟨W,_,hw⟩ := family_bound
    (fun j : κ × HIndex ι E => spatialBase b t a y Λ j.1 j.2) p.compact
    (fun j z hz => spatialBase_smooth t a y Λ j.1 j.2 (hs z hz)) h.field h.here h.gradient
  let M := max (max R (L+C)) (max V W)
  have h1 : V ≤ M := (le_max_left V W).trans (le_max_right _ _)
  have h2 : W ≤ M := (le_max_right V W).trans (le_max_right _ _)
  have h0 := hV.trans h1
  refine ⟨M*M+M, add_nonneg (mul_self_nonneg _) h0, ?_⟩
  intro M' hM α hn
  exact first_of_bounds (h.data p.compact) hs Λ hta hy h0 hM h.spacing
    (h.raw_spacing hj ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _)))
    (fun k i s z => (hv k i s z).2.trans h1)
    (fun l k i s z => ⟨(hw (l,k) i s z).1.trans h2, (hw (l,k) i s z).2.trans h2⟩)
    (h.raw_shifted p hn) (h.raw_recovered p hφ hc hy hL hn)

end Setup
end Cusp.StripNorm

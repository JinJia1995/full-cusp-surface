import Relabel
import GraphInterval

/-!
# Derivatives on a single label line

We keep time and all transverse coordinates fixed. The label itself
parametrizes the line, so its tangent is the distinguished direction.
Each point whose label lies in the closed strip has a representative
in the cell. Thus the low norm controls the difference of the two
spacings and its first two derivatives up to both endpoints.
-/
namespace Cusp.SimpleWave.Axes
open Set Strip Frame Chain
open scoped ContDiff
noncomputable section

variable {ι : Type} {κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ} (ax : Axes e t a y θ l lo up R)

def labelLine (s : ℝ) (z : Icc lo up) (p : ℝ) : D :=
  ax.point s z + (p-l (ax.point s z)) • e a

theorem labelLine_coord (s : ℝ) (z : Icc lo up) (p : ℝ) :
    θ (ax.labelLine s z p) = s ∧ l (ax.labelLine s z p) = p :=
  ⟨congrArg Prod.fst (ax.representative_coord (s,p) z),
    congrArg Prod.snd (ax.representative_coord (s,p) z)⟩

theorem labelLine_self (s : ℝ) (z : Icc lo up) :
    ax.labelLine s z (l (ax.point s z)) = ax.point s z := by
  simp [labelLine]

theorem labelLine_deriv (s : ℝ) (z : Icc lo up) (p : ℝ) :
    HasDerivAt (ax.labelLine s z) (e a) p := by
  simpa only [one_smul] using
    (((hasDerivAt_id' p).sub_const (l (ax.point s z))).smul_const (e a)).const_add (ax.point s z)

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first letter in a word acts first. Differentiating the
restriction acts last, so we commute this direction past the word. -/
theorem labelLine_spacing_deriv {q : D → Q ι E} (hq : ContDiff ℝ ∞ q)
    (s : ℝ) (z : Icc lo up) (j : List κ) (p : ℝ) :
    HasDerivAt (fun u => (mixed e j q (ax.labelLine s z u)).2.1.1)
      (mixed e (a :: j) q (ax.labelLine s z p)).2.1.1 p := by
  have hd : HasDerivAt (fun u => mixed e j q (ax.labelLine s z u))
      (directional e a (mixed e j q) (ax.labelLine s z p)) p :=
    ((contDiff_infty_iff_fderiv.mp (Composition.smooth e j hq)).1 _).hasFDerivAt.comp_hasDerivAt p
      (ax.labelLine_deriv s z p)
  rw [ValueRate.commute e a j hq,← mixed_cons] at hd
  exact (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).hasFDerivAt.comp_hasDerivAt p
    ((G ι E).hasFDerivAt.comp_hasDerivAt p hd)

end
end Cusp.SimpleWave.Axes

namespace Cusp.StripNorm.GraphInterval
open Set Strip Frame Chain Weights SimpleWave
open scoped ContDiff
noncomputable section

variable {ι : Type} {κ D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {A : E → E →L[ℝ] E} {U₀ : E}
  {period : ι → D} {n : ℕ} {lo up : Point n} {R t₀ Tmax s p : ℝ}
  {ax : Axes e t a y θ l lo up R}
  (g : GraphInterval e t a y b S ax.point r l A U₀ period t₀ Tmax)

def fiberJet (s : ℝ) (z : Icc lo up) (j : List κ) (p : ℝ) : ℝ :=
  (mixed e j (g.q-r) (ax.labelLine s z p)).2.1.1

theorem fiberJet_sub (s : ℝ) (z : Icc lo up) (j : List κ) (p : ℝ) :
    g.fiberJet s z j p =
      (mixed e j g.q (ax.labelLine s z p)).2.1.1 - (mixed e j r (ax.labelLine s z p)).2.1.1 := by
  have h := g.initial z
  exact congrArg (fun q : D → Q ι E => (q (ax.labelLine s z p)).2.1.1)
    (mixed_sub e j h.graph h.ref)

theorem fiberJet_deriv (s : ℝ) (z : Icc lo up) (j : List κ) (p : ℝ) :
    HasDerivAt (g.fiberJet s z j) (g.fiberJet s z (a :: j) p) p :=
  ax.labelLine_spacing_deriv ((g.initial z).graph.sub (g.initial z).ref) s z j p

theorem fiber_position_deriv (hs : s ∈ Icc t₀ g.stop) (z : Icc lo up) (hp : p ∈ Icc (-R) R) :
    HasDerivAt (fun u => g.φ (ax.labelLine s z u)) (g.q (ax.labelLine s z p)).2.1.1 p := by
  obtain ⟨w,_,hw⟩ := ax.relabel s z p hp
  change ax.point s w = ax.labelLine s z p at hw
  have h := g.eqn s hs w
  have hφ : mixed e [a] g.φ (ax.point s w) = (g.q (ax.point s w)).2.1.1 :=
    h.chart.phi_a.eq_of_nhds
  rw [hw] at hφ
  rw [← hφ]
  exact ((contDiff_infty_iff_fderiv.mp h.position).1 _).hasFDerivAt.comp_hasDerivAt p
    (ax.labelLine_deriv s z p)

variable [Fintype κ] [DecidableEq κ] {ψ : D → ℝ} {δ : ℝ}

/-- This estimate uses only the envelope on a single time slice. -/
theorem fiber_mixed_le (hψ : ContDiff ℝ ∞ ψ) (hlo : g.low (n+1) ψ s ≤ δ)
    (z : Icc lo up) (j : List κ) (hj : j.length ≤ 2) (hp : p ∈ Icc (-R) R) :
    ‖(mixed e j (g.q-r) (ax.labelLine s z p),mixed e j (g.φ-ψ) (ax.labelLine s z p))‖ ≤ δ := by
  letI := ax.nonempty
  obtain ⟨w,_,hw⟩ := ax.relabel s z p hp
  change ax.point s w = ax.labelLine s z p at hw
  have h := g.initial w
  have hf : ContDiff ℝ ∞ (g.q-r) := h.graph.sub h.ref
  have hφ : ContDiff ℝ ∞ (g.φ-ψ) := h.position.sub hψ
  have hn : j.length < 7 * sob (n+1) := by unfold sob; omega
  have hu := (envelope_le (n+1) e (join_smooth hf hφ) ax.continuous).mp hlo j hn w
  rw [join_mixed e j hf hφ,hw] at hu
  exact hu

theorem fiberJet_le (hψ : ContDiff ℝ ∞ ψ) (hlo : g.low (n+1) ψ s ≤ δ)
    (z : Icc lo up) (j : List κ) (hj : j.length ≤ 2) (hp : p ∈ Icc (-R) R) :
    |g.fiberJet s z j p| ≤ δ := by
  let v := mixed e j (g.q-r) (ax.labelLine s z p)
  have hv : ‖v‖ ≤ δ := (norm_fst_le _).trans (g.fiber_mixed_le hψ hlo z j hj hp)
  rw [← Real.norm_eq_abs]
  exact (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv))

theorem fiber_position_le (hψ : ContDiff ℝ ∞ ψ) (hlo : g.low (n+1) ψ s ≤ δ)
    (z : Icc lo up) (hp : p ∈ Icc (-R) R) :
    |g.φ (ax.labelLine s z p) - ψ (ax.labelLine s z p)| ≤ δ := by
  rw [← Real.norm_eq_abs]
  exact (norm_snd_le _).trans (g.fiber_mixed_le hψ hlo z [] (by simp) hp)

end
end Cusp.StripNorm.GraphInterval

import TerminalPrefixGraph
import RayJet

open Set Filter
open scoped Topology ContDiff

namespace Cusp.SimpleWave.Axes

open Cusp.Strip Cusp.Chain

variable {ι : Type} {κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ} (ax : Axes e t a y θ l lo up R)

/-- Coordinate derivative bounds on a spatial box give a Lipschitz bound
in the label sup norm, without assuming an orthogonal coordinate system. -/
theorem labelBox_lipschitz (s : ℝ) {H : D → E} (hs : ContDiff ℝ ∞ H)
    (j : ℕ) {B : ℝ}
    (hb : ∀ i z, ‖mixed e (i::List.replicate j a) H (ax.point s z)‖ ≤ B)
    (z z' : Icc lo up) :
    ‖mixed e (List.replicate j a) H (ax.point s z') -
      mixed e (List.replicate j a) H (ax.point s z)‖ ≤ (n+1 : ℝ)*B*‖z'.val-z.val‖ := by
  classical
  have hcol (i : Fin (n+1)) : ∃ k, ax.L (Pi.single i 1) = e k := by
    rcases ax.full i with hi | ⟨q,hq⟩
    · exact ⟨a,hi ▸ ax.normal⟩
    · exact ⟨y q,hq ▸ ax.transverse q⟩
  choose p hp using hcol
  let w := List.replicate j a
  let K := mixed e w H
  let V := Axes.origin e t s
  let zfun := fun τ : ℝ => (1-τ) • z.val + τ • z'.val
  let F := fun τ : ℝ => K (V + ax.L (zfun τ))
  let df := fun τ : ℝ => Cusp.Cell.rayColumn e p (z'.val-z.val) 1 K (V+ax.L (zfun τ))
  have kd : ContDiff ℝ ∞ K := Composition.smooth e _ hs
  have hD (τ : ℝ) : HasDerivAt F (df τ) τ :=
    Cusp.Cell.ray_column_deriv ax.L e p hp V z.val z'.val kd 0 τ
  have conv (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) : zfun τ ∈ Icc lo up :=
    (convex_Icc lo up) z.property z'.property (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
  have bd (τ : ℝ) (hτ : τ ∈ Ico (0:ℝ) 1) :
      ‖df τ‖ ≤ (n+1:ℝ)*B*‖z'.val-z.val‖ := by
    let q : Icc lo up := ⟨zfun τ,conv τ ⟨hτ.1,hτ.2.le⟩⟩
    change ‖∑ i : Fin (n+1), (z'.val-z.val) i • directional e (p i) K (ax.point s q)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (n+1), (‖z'.val-z.val‖*B) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        have hKi : ‖directional e (p i) K (ax.point s q)‖ ≤ B := by
          dsimp only [K]
          rw [ValueRate.commute e (p i) w hs, ← mixed_cons]
          exact hb (p i) q
        exact mul_le_mul (norm_le_pi_norm (z'.val-z.val) i) hKi (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; ring
  have hM := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun τ _ => (hD τ).hasDerivWithinAt) bd
  simpa only [F,zfun, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero, V, point] using hM

end Cusp.SimpleWave.Axes

#print axioms Cusp.SimpleWave.Axes.labelBox_lipschitz

namespace Cusp.StripNorm

open Frame Chain Weights SimpleWave Strip FromGraph

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ T Tmax R : ℝ} {n : ℕ} {lo up : Point n} {ax : Axes e t a y θ l lo up R}
  {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}
  {ψ : D → ℝ} {δ : ℝ}

/-- Uniform spatial control of the entire low graph jet on any smooth
slice. The reference constant is independent of the evolving field. -/
theorem terminalPrefixJet_space_modulus (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ)
    (p : Ico t₀ (min T Tmax)) (low : (g p).low (n+1) ψ p ≤ δ)
    (j : ℕ) (hj : j+1 < 7 * sob (n+1)) {B : ℝ}
    (hB : ∀ i z, ‖mixed e (i::List.replicate j a) (join r ψ) (ax.point p z)‖ ≤ B)
    (z z' : Icc lo up) :
    ‖terminalPrefixJet (g := g) j p z' - terminalPrefixJet (g := g) j p z‖ ≤
      (n+1 : ℝ)*(δ+B)*‖z'.val-z.val‖ := by
  let H := join (g p).q (g p).φ
  let W := join ((g p).q-r) ((g p).φ-ψ)
  let ref := join r ψ
  letI := ax.nonempty
  have hs : ContDiff ℝ ∞ H := join_smooth ((g p).initial z).graph ((g p).initial z).position
  have hr' : ContDiff ℝ ∞ ref := join_smooth hr hψ
  have hw : ContDiff ℝ ∞ W := join_smooth (((g p).initial z).graph.sub hr)
    (((g p).initial z).position.sub hψ)
  have bh (i : κ) (x : Icc lo up) : ‖mixed e (i::List.replicate j a) H (ax.point p x)‖ ≤ δ+B := by
    have hj' : (i::List.replicate j a).length < 7*sob (n+1) := by simpa using hj
    have bw := (envelope_le (n+1) e hw ax.continuous).mp low _ hj' x
    have he : mixed e (i::List.replicate j a) H (ax.point p x) =
        mixed e (i::List.replicate j a) W (ax.point p x) +
        mixed e (i::List.replicate j a) ref (ax.point p x) := by
      have eq : W = H-ref := rfl
      rw [eq,mixed_sub e _ hs hr']
      simp only [Pi.sub_apply, sub_add_cancel]
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add bw (hB i x))
  simpa only [terminalPrefixJet,dif_pos p.property,H] using ax.labelBox_lipschitz p hs j bh z z'

omit [DecidableEq ι] [DecidableEq κ] in
/-- A finite family of reference directional derivatives has a common
bound, independent of the smooth approximating solutions. -/
theorem reference_graph_spatial_bound (j : ℕ) (hr : ContDiff ℝ ∞ r) (hψ : ContDiff ℝ ∞ ψ)
    (s₀ s₁ : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Icc s₀ s₁, ∀ i z,
      ‖mixed e (i::List.replicate j a) (join r ψ) (ax.point s z)‖ ≤ B := by
  classical
  have one (i : κ) : ∃ B : ℝ, ∀ s ∈ Icc s₀ s₁, ∀ z : Icc lo up,
      ‖mixed e (i::List.replicate j a) (join r ψ) (ax.point s z)‖ ≤ B := by
    let F := fun p : ℝ × Icc lo up =>
      mixed e (i::List.replicate j a) (join r ψ) (ax.point p.1 p.2)
    have hc : Continuous F := (Composition.smooth e _ (join_smooth hr hψ)).continuous.comp ax.continuous
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set (Icc lo up)))).exists_bound_of_continuousOn
      (hc.continuousOn : ContinuousOn F (Icc s₀ s₁ ×ˢ univ))
    exact ⟨B,fun s hs z => hB (s,z) ⟨hs,mem_univ _⟩⟩
  choose B hB using one
  refine ⟨∑ i : κ, |B i|,fun s hs i z => (hB i s hs z).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |B i|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)

end Cusp.StripNorm
#print axioms Cusp.StripNorm.terminalPrefixJet_space_modulus
#print axioms Cusp.StripNorm.reference_graph_spatial_bound

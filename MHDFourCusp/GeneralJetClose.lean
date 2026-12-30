import MHDFourCusp.GeneralJetVariables

/-!
# Uniform approximation of the frozen input to the physical equations

A single linear error in the product norm controls the values and
the first two label derivatives. Both the comparison and the bounds
on its two inputs are independent of the chosen solution and graph.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set Triple
open PlaneEquations (Point pulled)
open PlaneRays (X α event Profile Background)
open PlaneFlow (Below)
open Interaction (spacing graph)
open Bootstrap (q)
open scoped ContDiff

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {φ : ℝ → State}
    {b τ C L R G D M ε : ℝ} {z : Point}

def jetCost (D M C G L τ : ℝ) :=
  max (D*τ) (max (max (StrongEstimate.total G*(2*M)*τ+M) (3*D))
    (compareCost (D*τ) M C G L τ))

theorem Window.variables (h : Window T K U b φ R 3 τ M C ε) (hf : PlaneProfile φ)
    (hp : ∀ x, 0 < T x) (co : StrongEstimate.Coeff K G) (hbk : background b ∈ K)
    (hL : 0 ≤ L) (hl : ∀ i, ∀ u ∈ K, ∀ v ∈ K,
      |eigenvalue i u - eigenvalue i v| ≤ L * ‖u-v‖) (hd : 0 ≤ D)
    (hm : ∀ y, Below T y → y.1 ≤ τ → ∀ i,
        Mixed.Bounds i U (X U i) (q (α U) i y) 3 1 D ε)
    (hz : Below T z) (ht : z.1 ≤ τ) (i : Family) :
    ‖lift (0,1) (nonlinear U (X U i) ε) (q (α U) i z) -
      lift (0,1) (free b φ i) (q (α U) i z)‖ ≤ jetCost D M C G L τ * ε := by
  have he := h.pos
  have hj : ‖lift (0,1) (Interaction.spacing (X U i)) (q (α U) i z) -
      ((1,0,0) : Triple ℝ)‖ ≤ D*τ*ε := by
    have hb (s) (hs : s ∈ Icc 0 z.1) := hm _ (h.bg.event_below i hz hs) (hs.2.trans ht) i
    exact (spacing_jet h.bg hp hz i (by decide : 2 ≤ 3) hb).trans
      ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring))
  have hx : ContDiffAt ℝ ∞ (X U i) (q (α U) i z) := ((h.bg.velocity i).travel hz).smooth
  have hg : graph (X U i) (q (α U) i z) = z := h.bg.event_end i hz
  have hs : ContDiffAt ℝ ∞ U (graph (X U i) (q (α U) i z)) :=
    by rw [hg]; exact (h.bg.smooth z hz).self_of_nhds
  have ho : U (graph (X U i) (q (α U) i z)) ∈ oblique := by
    rw [hg]
    exact (h.bg.physical z hz).admissible
  have huv : ContDiffAt ℝ ∞ (pulled U (X U i)) (q (α U) i z) :=
    hs.comp _ (contDiffAt_fst.prodMk hx)
  have hr : ‖pulled U (X U i) (q (α U) i z) - background b‖ ≤
      (StrongEstimate.total G*(2*M)*τ + M)*ε := by
    rw [pulled,Function.comp_apply,hg]
    exact h.state co hz ht
  have hu := pulled_jet huv (by decide : 1 ≤ 3) (hm z hz ht i) hr
  have hw (j : Family) := h.wave_jet hf co hbk hL hl hz ht i j le_rfl hj
  refine variable_distance (nonlinear_smooth ε hx hs ho) hf
    (hj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)) ?_ ?_
  · refine hu.trans ?_
    rw [← mul_assoc (3:ℝ) D ε,← max_mul_of_nonneg _ _ he.le]
    exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) he.le
  · exact fun j => (hw j).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) he.le)

theorem variable_jets {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, R < |x| → φ p x = 0)
    (hk : IsCompact K) (hv : Convex ℝ K) (ho : K ⊆ oblique)
    (hK : ∀ p, background (b p) ∈ K) (ht : 0 < τ) :
    ∃ D B : ℝ, 0 ≤ D ∧ 0 < B ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Background T U (b p) K → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → z.1 ≤ τ → ∀ i,
        let v := lift (0,1) (nonlinear U (X U i) ε) (q (α U) i z)
        let w := lift (0,1) (free (b p) (φ p) i) (q (α U) i z)
        ‖v-w‖ ≤ D*ε ∧ ‖v‖ ≤ B ∧ ‖w‖ ≤ B := by
  obtain ⟨M,C,_,_,w⟩ := windows hb hc h hf hs 3 hk ho ht
  obtain ⟨d,hd,short⟩ := short_mixed hb hc h hf hs 3 hk ho ht
  obtain ⟨L,hL,hl⟩ := speed_cost hk hv ho
  obtain ⟨G,co⟩ := StrongEstimate.compact_coeff hk ho
  obtain ⟨Q,hQ⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
  let A := max 1 (max Q M)
  let D := jetCost d M C G L τ
  have hD : 0 ≤ D := (mul_nonneg hd ht.le).trans (le_max_left _ _)
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨D,D+A,hD,add_pos_of_nonneg_of_pos hD (zero_lt_one.trans_le hA),?_⟩
  filter_upwards [w,short] with ε he hshort
  intro p T U bg hp h₀ z hz hτ i
  have win := he p T U bg hp h₀
  have hh := win.variables (h p) hp co (hK p) hL.le hl hd (hshort p T U bg hp h₀) hz hτ i
  have hw := free_norm (h p) hA
    (b := b p) ((hQ _ (hK p)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun j m hm y => (win.jets j m (by omega) y).1.trans
      ((le_max_right _ _).trans (le_max_right _ _))) i (q (α U) i z)
  exact ⟨hh,(norm_le_norm_add_norm_sub' _ _).trans ((add_le_add hw
    (hh.trans (mul_le_of_le_one_right hD win.small))).trans_eq (add_comm _ _)),
    hw.trans (le_add_of_nonneg_left hD)⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.variable_jets

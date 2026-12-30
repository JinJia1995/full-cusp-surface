import MHDFourCusp.EntranceCellComparison

/-!
# Bounds for the packed pressure state

The comparison uses the original physical point associated to each
perturbed pressure label. The residual V is compared to the regular
plane residual at that point. No derivative of the singular plane
gradient enters this step.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.PressureRows (CartesianJet atJet)
open MHD.PressureWord (Q pack)

variable {η M H J : ℝ}

structure Small (i : Family) (ε ρ L κ η M : ℝ) : Prop where
  read : (price i ρ + L) * ε < η
  flat : L * ε < (fixedSelection i).r
  close : firstCost i L ρ M * ε ≤ κ

theorem eventually_small (ρ L : ℝ) (hκ : 0 < κ) (ha : Reading i η M) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Small i ε ρ L κ η M := by
  have ne (a : ℝ) {r : ℝ} (h : 0 < r) : ∀ᶠ ε in 𝓝 (0:ℝ), a * ε < r :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa using h)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    ((ne (price i ρ + L) ha.radius).and ((ne L (fixedSelection i).radius).and
      (ne (firstCost i L ρ M) hκ)))] with ε he
  exact ⟨he.1,he.2.1,he.2.2.le⟩

/-- Comparison in units set by J, the spacing of the reference. -/
structure Comparison (i : Family) (q : ℕ) (ε ρ L M J : ℝ) (v u : Q) : Prop where
  close : dist (v.1,v.2.1.2) (rest,0) ≤ firstCost i L ρ M * ε
  weighted : dist (convert ε J v) (convert ε J u) ≤ M * price i ρ * ε^(q-1)

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
  (ha : Reading i η M) (hc : Small i ε ρ L κ η M)
include h g hg ha hc in
theorem compare_at (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) (y : Y 2) :
    let z := w.base (s,b) y
    let v := jetAt u.sol z
    v ∈ ((fixedSelection i).scaled h.time.pos.ne').accepted ∧
      Comparison i q ε ρ L M (w.J (s,b)) (pack (atJet (branch i ε) v)) (planeState w (s,b)) := by
  intro z v
  let J := w.J (s,b)
  let V := weighted (J/ε) v
  let W := weighted (J/ε) (jetAt d.sol z)
  have he := h.time.pos
  have hu := h.time.small
  obtain ⟨hj,hj'⟩ := hg.price_bound h.time hs hb
  have hy := g.box hs hb
  have ht := (g.incoming _ hs).2
  have hd := (Reference.smooth_physical h.ready h.plane w hy ht y).1
  have h₁ : dist V W ≤ price i ρ * ε^(q-1) :=
    weighted_error (g.points s hs b hb y).toCloseAt h.order hd
      (by have := h.gain; omega) he hu (price_one i ρ) hj hj'
  have h₂ : dist W (fixedSelection i).axisJet ≤ L * ε :=
    Reference.weighted_close h.ready h.plane hg.toAccurate (fixedSelection i) hy ht y
  have hp := zero_lt_one.trans_le (price_one i ρ)
  have h₃ : dist V (fixedSelection i).axisJet ≤ (price i ρ + L) * ε := by
    rw [add_mul]
    have hq : ε^(q-1) ≤ ε := by
      simpa using pow_le_pow_of_le_one he.le hu (show 1 ≤ q-1 by have := h.gain; omega)
    exact (dist_triangle _ W _).trans (add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_left hq hp.le)) h₂)
  have hV := h₃.trans_lt hc.read
  have hW := h₂.trans_lt ((le_add_of_nonneg_left (mul_pos hp he).le).trans_lt
    (show price i ρ * ε + L * ε < η by rw [← add_mul]; exact hc.read))
  have hr : readJet i V = convert ε J (pack (atJet (branch i ε) v)) :=
    read_at i he hj v
  refine ⟨ha.accepted he (div_pos hj he) hV,?_,?_⟩
  · have hw := (ha.lipschitz hV (by rw [dist_self]; exact ha.radius)).trans
      (mul_le_mul_of_nonneg_left h₃ ha.cost.le)
    rw [hr,read_axis,← mul_assoc] at hw
    simp only [convert,Prod.dist_eq,max_le_iff] at hw
    rw [Prod.dist_eq]
    exact max_le hw.1 hw.2.1.2
  have hn : dist (w.Z (s,b)) rest < (fixedSelection i).r := by
    rw [dist_eq_norm]
    exact (hg.all _ hy).state.trans_lt hc.flat
  have hw : readJet i W = convert ε J (planeState w (s,b)) :=
    read_plane he w hy hj hn (Reference.weighted_eq h.ready h.plane w hy ht y)
  rw [← hr,← hw,mul_assoc]
  exact (ha.lipschitz hV hW).trans (mul_le_mul_of_nonneg_left h₁ ha.cost.le)

def residualCost (i : Family) (ρ M : ℝ) := M * price i ρ / floor i

theorem residualCost_pos (i : Family) (ρ : ℝ) (hm : 0 < M) : 0 < residualCost i ρ M :=
  div_pos (mul_pos hm (zero_lt_one.trans_le (price_one i ρ))) (floor_pos i)

theorem Comparison.residual {v u : Q} (c : Comparison i q ε ρ L M J v u)
    (hq : 54 ≤ q) (he : 0 < ε) (hs : ε ≤ 1) (hm : 0 < M)
    (hj : floor i * ε^50 ≤ J/ε) :
    dist v.2.2 u.2.2 ≤ residualCost i ρ M * ε^3 := by
  have hw := c.weighted
  simp only [convert,Prod.dist_eq,max_le_iff] at hw
  have hh : dist ((J/ε) • v.2.2) ((J/ε) • u.2.2) ≤ M * price i ρ * ε^(q-1) := by
    rw [Prod.dist_eq,max_le_iff]
    exact hw.2.2
  have hf := floor_pos i
  have ha := mul_pos hf (pow_pos he 50)
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (ha.trans_le hj)] at hh
  refine (mul_le_mul_left ha).mp ((mul_le_mul_of_nonneg_right hj dist_nonneg).trans
    (hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le hs
      (show 53 ≤ q-1 by omega)) (mul_pos hm (zero_lt_one.trans_le (price_one i ρ))).le).trans_eq ?_)))
  unfold residualCost
  field_simp
  ring

theorem Comparison.residual_norm {v u : Q} (c : Comparison i q ε ρ L M J v u)
    (hq : 54 ≤ q) (he : 0 < ε) (hs : ε ≤ 1) (hm : 0 < M) (hl : 0 < L)
    (hj : floor i * ε^50 ≤ J/ε) (hu : ‖u.2.2‖ ≤ L * ε^3) :
    ‖v.2.2‖ ≤ (L + residualCost i ρ M) * ε^3 ∧ ‖v.2.2‖ ≤ L + residualCost i ρ M := by
  have hw := c.residual hq he hs hm hj
  have hn := norm_sub_norm_le v.2.2 u.2.2
  rw [← dist_eq_norm] at hn
  have hv : ‖v.2.2‖ ≤ (L + residualCost i ρ M) * ε^3 := by linarith only [hn,hu,hw]
  exact ⟨hv,hv.trans (mul_le_of_le_one_right (add_pos hl (residualCost_pos i ρ hm)).le
    (pow_le_one₀ he.le hs))⟩

/-- This bound is uniform in ε and in the time prefix. -/
def stateBound (i : Family) (ρ L κ M : ℝ) :=
  max (‖rest‖ + κ) (max 1 (L + residualCost i ρ M))

theorem stateBound_pos (i : Family) (ρ L κ M : ℝ) : 0 < stateBound i ρ L κ M :=
  zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))

theorem packed_bound {v : Q} (hu : dist (v.1,v.2.1.2) (rest,0) ≤ κ)
    (hj : 0 < v.2.1.1) (hj' : v.2.1.1 ≤ 1)
    (hv : ‖v.2.2‖ ≤ L + residualCost i ρ M) : ‖v‖ ≤ stateBound i ρ L κ M := by
  rw [Prod.dist_eq,max_le_iff,dist_zero_right] at hu
  have hs : ‖v.1‖ ≤ ‖rest‖ + κ := by
    linarith only [hu.1,norm_sub_norm_le v.1 rest,dist_eq_norm v.1 rest]
  have hk := hu.2.trans (le_add_of_nonneg_left (norm_nonneg rest))
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hj]
  exact max_le (hs.trans (le_max_left _ _))
    (max_le (max_le (hj'.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (hk.trans (le_max_left _ _))) (hv.trans ((le_max_right _ _).trans (le_max_right _ _))))

end MHDFourCusp.Terminal.EntranceCell
end

import MHDFourCusp.GeneralArrivalBall
import MHDFourCusp.GeneralMixedSample
import MHDFourCusp.GeneralConvex

/-!
# All mixed words converge with the required accuracy on the same development
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
open CartesianEnergy.FiniteLimit (lowerDomain along finite_sub)
open PressureWord (step)
open CartesianEnergy.Sobolev (H embed representative open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ} {S K : Set State}

theorem compared (ref : General.Reference N n β φ ε B L d τ G T U)
    {u : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))}
    (arr : Arrival N q ε F p β φ ξ c G U u) (hk : k+3 ≤ N)
    (sub : Metric.closedBall (background β) c ⊆ K) (small : L*ε ≤ c)
    {z} (hz : z ∈ lowerDomain G ε) (ht : 0 < clock z) :
    Mixed.Compared k q K L ε u.sol (planeLift U) z := by
  have hy : Buffered G ε (planeProj z) := below_closed hz
  have seen := ref.present _ hy
  have sm := (physical ref.regular seen).1
  have pos := ref.amplitude.1
  have vK : planeLift U z ∈ K := sub (Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]; exact (ref.state _ hy).small.trans small))
  refine ⟨⟨pos,ref.amplitude.2.le⟩,sub (arr.range _ hz),vK,arr.smooth _ hz ht,sm,?_,?_,?_,?_⟩
  · filter_upwards [u.nhds_of_pos (arr.inside hz) ht,
      clock.continuous.continuousAt.eventually (lt_mem_nhds ht)] with y h hy
    apply eq_neg_of_add_eq_zero_left
    rw [Fin.sum_univ_succ,← add_assoc]
    exact u.solves y h hy
  · filter_upwards [ambient ref.regular seen] with y h
    exact eq_neg_of_add_eq_zero_left h.2
  · intro α ha
    exact (jet_le_iterated α sm).trans ((projected_norm _ ref.regular seen).trans
      ((ref.state _ hy).high _ (by omega)))
  intro α ha hl
  obtain ⟨a,hα⟩ := JetEstimate.spatial_word ha
  have err := arr.comparison z hz ht α.length (by omega) a
  rw [spaceJet,hα,JetEstimate.jet_sub (arr.smooth _ hz ht) sm] at err
  exact err.trans (half_le_self (pow_nonneg pos.le _))

def mixedExponent (N q : ℕ) := 102*(N-4)+q+1

def MixedClose (k q : ℕ) (ε : ℝ) (G : ℝ → ℝ) (U : PlaneRays.Profile) (V : Field) :=
  ∀ z ∈ lowerDomain G ε, 0 < clock z → ∀ α : PressureWord.Word, α.length ≤ k →
    ‖PressureWord.jet α (V-planeLift U) z‖ ≤ ε^q

def ErrorBound (N q : ℕ) (K : Set State) (L ε : ℝ) : Prop :=
  ∀ {u v x}, Mixed.Compared (N-4) (mixedExponent N q) K L ε u v x →
    ∀ α : PressureWord.Word, α.length ≤ N-4 →
      ‖PressureWord.jet α u x-PressureWord.jet α v x‖ ≤ ε^q

theorem mixed_limit (ref : General.Reference N n β φ ε B L d τ G T U)
    {η : ℕ → Space → State}
    {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}
    (arr : ∀ i, Arrival N (mixedExponent N q) ε F p β φ (η i) c G U (u i))
    (hN : 5 ≤ N) (sub : Metric.closedBall (background β) c ⊆ K) (small : L*ε ≤ c)
    (bound : ErrorBound N q K L ε)
    (smooth : ∀ z ∈ lowerDomain G ε, 0 < clock z → ContDiffAt ℝ (↑(N-4) : WithTop ℕ∞) V z)
    (lim : ∀ z ∈ lowerDomain G ε, 0 < clock z → ∀ α : PressureWord.Word, α.length ≤ N-4 →
      Tendsto (fun i => PressureWord.jet α (u i).sol z) along (𝓝 (PressureWord.jet α V z))) :
    MixedClose (N-4) q ε G U V := by
  intro z hz ht α ha
  have hv := smooth _ hz ht
  have hs := (physical ref.regular (ref.present _ (show Buffered G ε (planeProj z) from below_closed hz))).1
  rw [finite_sub _ (hv.of_le (by exact_mod_cast ha)) (hs.of_le
    (WithTop.coe_le_coe.mpr (le_top (a := (α.length : ℕ∞)))))]
  exact le_of_tendsto ((lim z hz ht α ha).sub tendsto_const_nhds).norm
    (Eventually.of_forall fun i => bound (compared ref (arr i) (by omega) sub small hz ht) α ha)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.compared
#print axioms MHDFourCusp.MHD.General.Comparison.mixed_limit

import MHDFourCusp.EntranceCellPeriodic
import MHDFourCusp.PressureExchange

/-!
# A common spectral neighborhood in the pressure normalization

The left row is divided by ε and the right vector is multiplied by
ε. The speed and the simple kernel are unchanged. Thus we may choose
the compact range and the bound on the transverse symbols before ε.
The constant for the commuted high order estimate may depend on ε.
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


open MHD.PressureRows (Eigen Args Slopes)
open MHD.PressureWord (Q symbols state symbol_regular normalIndex sideIndex)
open MHD.PressureWord.Top (form form_smooth Controlled Envelope)
open StripNorm (UniformTest localCost)

structure Spectral (e : Eigen) (v : Args) : Prop where
  domain : v.1 ∈ Ω
  speed : ContDiffAt ℝ ∞ e.speed v
  vector : ContDiffAt ℝ ∞ e.vector v
  regular : e.Regular v
  kernel : LinearMap.ker (e.M v).toLinearMap = Submodule.span ℝ ({e.vector v} : Set State)

theorem Spectral.scale {e : Eigen} {v : Args} (h : Spectral e v) (he : 0 < ε) :
    Spectral (e.scaled ε) v := by
  refine ⟨h.domain,h.speed,contDiffAt_const.smul h.vector,h.regular.scale he.ne',?_⟩
  change LinearMap.ker (e.M v).toLinearMap = Submodule.span ℝ ({ε • e.vector v} : Set State)
  rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr he.ne')]
  exact h.kernel

structure Radius (i : Family) (r H : ℝ) : Prop where
  pos : 0 < r
  bound : 0 < H
  small : 2*r ≤ (fixedSelection i).r
  spectral : ∀ {v : Args}, dist v (rest,0) ≤ 2*r → Spectral (fixedSelection i).e v
  transverse : Envelope (fixedSelection i).e rest r H

theorem radius (i : Family) : ∃ r H, Radius i r H := by
  let e := (fixedSelection i).e
  have hb := (fixedSelection i).branch
  obtain ⟨η,hη,H,hH,hc⟩ := PressureWord.Top.envelope hb rest_oblique
  have dom : ∀ᶠ w in 𝓝 (rest,(0:Slopes)), w.1 ∈ Ω :=
    (continuous_fst.tendsto _).eventually (domain_open.mem_nhds rest_oblique.1)
  obtain ⟨v,hv,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hb.smooth.and dom)
  have hp := (fixedSelection i).radius
  refine ⟨min η (min (v/2) ((fixedSelection i).r/2)),H,by positivity,hH,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · intro w hw
    have hh : dist w (rest,0) ≤ v := hw.trans ((mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := @hs w (Metric.mem_closedBall.mpr hh)
    exact ⟨h₅,h₁,h₂,h₃,h₄⟩
  exact fun w hw => hc w (hw.trans (min_le_left _ _))

/-- The compact set has no lower restriction on the spacing. -/
def rangeSet (r R : ℝ) : Set Q :=
  Metric.closedBall (0:Q) R ∩ Normal.Symbols.uk ⁻¹' Metric.closedBall (rest,0) r

def neighborhood (r : ℝ) : Set Q := Normal.Symbols.uk ⁻¹' Metric.ball (rest,0) (2*r)

theorem in_range {f : PressureRows.Chart} {z : Space 2} (ha : dist (f.args z) (rest,0) ≤ r)
    (hb : ‖state f z‖ ≤ R) : state f z ∈ rangeSet r R :=
  ⟨Metric.mem_closedBall.mpr (by simpa using hb),ha⟩

namespace Radius
variable {H : ℝ} (h : Radius i r H)
include h

theorem scaled (he : 0 < ε) {v : Args} (hv : dist v (rest,0) ≤ r) :
    Spectral (branch i ε) v :=
  (h.spectral (hv.trans (by linarith only [h.pos]))).scale he

theorem envelope (ε : ℝ) : Envelope (branch i ε) rest r H := h.transverse

theorem region (he : 0 < ε) (R : ℝ) :
    NormalRows.Region (symbols (branch i ε)) (rangeSet r R) (neighborhood r) ∧
    (∀ z ∈ rangeSet r R, z.1 ∈ Ω) ∧
    ∃ M L : ℝ, UniformTest (symbols (branch i ε)) form (rangeSet r R) M L := by
  let f : Q → Args := Normal.Symbols.uk
  have hf : Continuous f := continuous_fst.prodMk (continuous_snd.fst.snd)
  have hk : IsCompact (rangeSet r R) :=
    (isCompact_closedBall _ _).inter_right (Metric.isClosed_closedBall.preimage hf)
  have inc : rangeSet r R ⊆ neighborhood r := by
    intro z hz
    have ha : dist (f z) (rest,0) ≤ r := hz.2
    exact ha.trans_lt (by linarith only [h.pos])
  have hs (z) (hz : z ∈ rangeSet r R) : Spectral (branch i ε) (f z) := h.scaled he hz.2
  have hr : NormalRows.Region (symbols (branch i ε)) (rangeSet r R) (neighborhood r) := by
    refine ⟨hk,Metric.isOpen_ball.preimage hf,inc,?_,?_⟩
    · intro z hz
      have hh : dist (f z) (rest,0) < 2*r := hz
      have hc := (h.spectral hh.le).scale he
      exact symbol_regular (z := z) (b := branch i ε) hc.domain hc.speed hc.vector
    · intro z hz
      have hv := hs z hz
      exact ⟨Cusp.Branch.bilinear (metric z.1),hv.regular.unit.self_of_nhds,
        metric_comm _,metric_pos hv.domain,symmetric.shifted_adjoint (f z) hv.domain _,hv.kernel⟩
  have ha (z) (hz : z ∈ rangeSet r R) : z.1 ∈ Ω := (hs z hz).domain
  refine ⟨hr,ha,?_⟩
  exact StripNorm.uniform_test (S := form) hr
    (fun z hz => (form_smooth (ha z hz)).continuousAt.continuousWithinAt)
    (fun z hz => metric_pos (ha z hz)) (fun z _ => metric_comm z.1)

theorem controlled (he : 0 < ε) (R : ℝ) (hd : 0 ≤ D) :
    ∃ B > (0:ℝ), Controlled (branch i ε) rest r R D B := by
  obtain ⟨hr,ha,M,L,g⟩ := h.region he R
  obtain ⟨P,CD,s⟩ := g.high_range hr.compact (fun z hz => form_smooth (ha z hz))
    none normalIndex sideIndex hd
  refine ⟨2 * localCost (Fin 2) M L P + CD,
    add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (StripNorm.localCost_pos _ _ _ _))
      s.flux.nonneg,?_⟩
  intro f z hf hq hw hR hv hj α hn
  rw [← hf] at s g
  exact hq.uniform_coefficient s g (in_range hw hR) hv hj hn

end Radius

end MHDFourCusp.Terminal.EntranceCell
end

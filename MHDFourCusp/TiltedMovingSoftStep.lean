import MHDFourCusp.TiltedJointContinuity
import MHDFourCusp.TiltedMovingSoftIntegrate
import MHDFourCusp.TiltedMovingSoftBudget

/-!
# Integrating a full derivative layer without a singular end time constant
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open MeasureTheory
open Higher (density_nonneg)

def lowerScale (N n : ℕ) (r : ℝ) (μ : ℝ → ℝ) (s : ℝ) :=
  Higher.base (Higher.level N n) r (μ s)

theorem lower_step {N n : ℕ} {κ R E D V M A P B H : ℝ}
    (hn : 0 < n) (hN : n+1 ≤ N) (hk : 0 < κ) (hR : 0 ≤ R)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hV : 0 ≤ V) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {k : Cut} {b : Box} {μ : ℝ → ℝ} {L c K C : ℝ},
      let w := lowerScale N n (μ b.start) μ
      let p := lowerScale N (n+1) (μ b.start) μ
      k.N = N → k.Regular b → Time.Clock μ b.start b.stop (κ*ε) →
      μ b.start ≤ R*ε^51 → (∀ z ∈ Icc b.lo b.hi, b.weight z ≤ 1) →
      Hierarchy.cutVariation b ≤ V → k.CollarJets b H →
      b.On (fun x => k.Core x (μ (x none)) ε M L c P A B K C) →
      (∀ s ∈ Icc b.start b.stop, k.RawMass b ε (n+1) (p s) s D) →
      (∀ s ∈ Ico b.start b.stop, ∀ z ∈ Icc b.lo b.hi, ∀ v : ℝ, v ≤ 0 →
        k.lowerBulk n (w s) v (event s z) ≤ E * (Higher.rate (Higher.level N n)
          (μ b.start) (μ s) * plainDensity k.q k.F ε (n+1) (p s) (event s z))) →
      k.lowerEnergy b n w b.stop ≤ k.lowerEnergy b n w b.start + 1 := by
  let a := Higher.level N n
  have ha : a ∈ Ioc (0:ℝ) 1 := Higher.level_mem hn (by omega)
  let Q := lowerPrice n V M A P B H
  have hQ : 0 ≤ Q := lowerPrice_nonneg _ _ _ _ _ _ hV
  have fee := Higher.additive_budget ha.1 hk (add_nonneg (mul_nonneg hE hD) hQ) hR
  filter_upwards [fee,Ioo_mem_nhdsGT zero_lt_one] with ε pay he
  intro k b μ L c K C w p eq h clock cap hw hv collar core prev bulk
  have hn' : n+1 ≤ k.N := hN.trans_eq eq.symm
  have wc : Time.Clock w b.start b.stop (a*(κ*ε)) := Higher.base_clock clock ha
  have start := clock.pos _ (left_mem_Icc.mpr clock.ordered)
  refine pay clock cap zero_le_one (h.lower_cont hn' wc) ?_
  intro s hs
  have ht := Ico_subset_Icc_self hs
  have hμ := clock.pos s ht
  have hr := Closing.fall clock ht
  have wh : w s ∈ Ioc (0:ℝ) 1 := ⟨wc.pos _ ht,Cusp.Hierarchy.clock_le_one wc ht⟩
  obtain ⟨v,der,fall⟩ := wc.falls _ hs
  have neg := fall.trans (neg_nonpos.mpr wc.rate.le)
  refine ⟨_,h.lower_rate hn' hs wh.1 der,?_⟩
  let Z := Higher.rate a (μ b.start) (μ s)
  have hZ : 1 ≤ Z := rate_one ha.2 hμ hr clock.initial
  have hZ₀ := zero_le_one.trans hZ
  have mult : 0 ≤ E * Z := mul_nonneg hE hZ₀
  have price : E*D+Q ≤ (E*D+Q)/ε^4 :=
    le_div_self (add_nonneg (mul_nonneg hE hD) hQ) (pow_pos he.1 _)
      (pow_le_one₀ he.1.le he.2.le)
  have hp : 0 ≤ p s := (Higher.base_pos _ start hμ).le
  have cp (z) (hz : z ∈ Icc b.lo b.hi) : k.Core (event s z) (μ s) ε M L c P A B K C := by
    simpa only [event_none] using core s ht z hz
  have hj (z) (hz : z ∈ Icc b.lo b.hi) : 0 ≤ k.q.J (k.F (event s z)) :=
    hμ.le.trans (cp z hz).transport.spacing
  have inside := h.lower_mass_bound hn' ht hp hj hw mult (prev s ht)
    (fun z hz => (bulk s hs z hz v neg).trans_eq (mul_assoc _ _ _).symm)
  have edge := lowerFaces_bound (m := μ s) ht wh hn' cp hv collar
  calc
    _ ≤ E*Z*D + Q := add_le_add inside edge
    _ ≤ E*Z*D + Q*Z := add_le_add le_rfl (le_mul_of_one_le_right hQ hZ)
    _ = (E*D+Q)*Z := by ring
    _ ≤ (E*D+Q)/ε^4*Z := mul_le_mul_of_nonneg_right price hZ₀
    _ = _ := (mul_one _).symm

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.lower_step

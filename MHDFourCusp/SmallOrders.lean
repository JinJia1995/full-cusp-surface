import MHDFourCusp.SmallSquare
import MHDFourCusp.SmallJetData
import MHDFourCusp.SmallWeightIntegrated

/-!
# Fixing one order for the four magnetosonic charts

The compression rate is ε times a fixed positive number. We compare
the coefficient with the same multiple of ε and choose the order using
the ratio. One extra unit accommodates changes after the entrance.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.CartesianEnergy (Localized SmallData)
open MHD.PressureWord

open MHD.PressureWord.SmallCoefficient (Low)

variable {E A H M K G Y Z D₁ Λ : ℝ} {n n₀ : ℕ} {B : Box}
  {f : PressureRows.Chart} {cut : ℝ → ℝ}

structure FixedOrder (i : Family) (κ E D₁ Λ : ℝ) (n₀ : ℕ) : Prop where
  pos : 0 < Λ
  size : 32 ≤ n₀
  high : ∀ n ≥ n₀, Top.Large n Λ (fraction i)
  low : ∀ n ≥ n₀, 2 ≤ 9/10 * (n:ℝ) - 6/5 * Weights.s₀ 3
  coefficient : ∀ {ε : ℝ} {B : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {A : ℝ},
    0 < ε → ε ≤ 1 → f.e = branch i ε →
    Top.Tube B f v rest κ E A (fraction i * ε) →
    B.On (fun z => Low f z ε (D₁+1)) → Top.ControlledOn B f (Λ*ε)

theorem fixed_order (hr : Radius i κ H) (E : ℝ) (hD : 1 ≤ D₁) :
    ∃ Λ n₀, FixedOrder i κ E D₁ Λ n₀ := by
  obtain ⟨reg,dom,M,H₁,g⟩ := hr.region (show 0 < (1:ℝ) from zero_lt_one) E
  have one : branch i 1 = (fixedSelection i).e := by
    simp [branch, PressureRows.Eigen.scaled]
  rw [one] at reg g
  obtain ⟨Λ,hΛ,hc⟩ := SmallCoefficient.uniform reg dom g (show 1 ≤ D₁+1 by linarith)
  obtain ⟨k,hk⟩ := Top.threshold Λ (fraction i)
  obtain ⟨m,hm⟩ := exists_nat_gt ((10:ℝ)/9 * (2 + 6/5 * Weights.s₀ 3))
  refine ⟨Λ,max 32 (max k m),hΛ,le_max_left _ _,fun n hn => hk n (by omega),?_,?_⟩
  · intro n hn
    have hv : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    linarith only [hm,hv]
  intro ε B f v A he hu hf ht hl s hs z hz α hα
  exact hc he hu hf (ht.smooth s hs z hz)
    (in_range (ht.close s hs z hz) (ht.bounded s hs z hz))
    (ht.upper s hs z hz) (hl s hs z hz) hα

theorem four_orders {κ H : Family → ℝ} (hr : ∀ i, LowRadius i (κ i) (H i))
    (E : Family → ℝ) (hD : 1 ≤ D₁) :
    ∃ (Λ : Family → ℝ) (n₀ : ℕ), ∀ i, FixedOrder i (κ i) (E i) D₁ (Λ i) n₀ := by
  choose Λ m ho using fun i => fixed_order (hr i).toRadius (E i) hD
  obtain ⟨k,hk⟩ := (Finset.univ.image m).exists_le
  refine ⟨Λ,k,fun i => ?_⟩
  have hm := hk _ (Finset.mem_image_of_mem m (Finset.mem_univ i))
  exact ⟨(ho i).pos,(ho i).size.trans hm,fun n hn => (ho i).high n (hm.trans hn),
    fun n hn => (ho i).low n (hm.trans hn),(ho i).coefficient⟩

namespace FixedOrder
variable (o : FixedOrder i κ E D₁ Λ n₀)
include o

theorem scaled (he : 0 < ε) (hn : n₀ ≤ n) :
    Top.Large n (Λ*ε) (fraction i * ε) :=
  (o.high n hn).scale he.ne'

theorem reached (he : 0 < ε) (hu : ε ≤ 1) (hf : f.e = branch i ε)
    (ht : Top.Tube B f cut rest κ E A (fraction i * ε))
    (hj : B.On (fun z => Low f z ε D₁)) : Top.ControlledOn B f (Λ*ε) := by
  refine o.coefficient he hu hf ht (fun s hs z hz => ?_)
  exact (hj s hs z hz).change he hu (by simp [sq_nonneg]) (fun _ => by simp [sq_nonneg])

theorem continuation {B' : Box} {f' : PressureRows.Chart} {D₂ I : ℝ}
    (hf : SmallJetFace B f ε D₁) (hp : PressureTrace i B f ε E I)
    (hm : MatchesFace B f B' f') (he : 0 < ε) (hu : ε ≤ 1) (hb : f'.e = branch i ε)
    (ht : Top.Tube B' f' cut rest κ E A (fraction i * ε))
    (hd : Second B' f' D₂) (hD : 0 < D₂) (hs : 2 * max A D₂ * ε^48 ≤ 1) :
    Top.ControlledOn B' f' (Λ*ε) :=
  o.coefficient he hu hb ht (hf.continuation hp hm ht hd he hu hD hs)

theorem estimates (hr : Radius i κ H) (he : 0 < ε)
    (g : StripNorm.UniformTest (symbols f.e) Top.form (rangeSet κ E) Y Z)
    (h : Energy B f δ κ (fraction i * ε) H E A G) (hc : Top.ControlledOn B f (Λ*ε))
    (n : ℕ) (hn : n₀ ≤ n) :
    Estimates B f δ (fraction i * ε) H E G (Hierarchy.constant Y Z) n := by
  have hl := o.scaled he hn
  have hp := o.low n hn
  have hΛ := (mul_pos o.pos he).le
  obtain ⟨F,hF,hB⟩ := finite_slice h.top.toStrip n
  have hb := hB _ (left_mem_Icc.mpr B.time)
  exact ⟨fun _ hs => Hierarchy.compare h.top h.low g h.range n hs,
    ⟨F,hF,hb,Hierarchy.entrance_energy h.top h.low g h.range hp hb⟩,
    h.top.squares_on hc hΛ h.envelope hr.bound hl hp,
    Hierarchy.signed_on h.top h.low hc hΛ h.envelope hr.bound hl hp,
    fun _ hs => Hierarchy.reduced_on h.top h.low hc hΛ h.envelope hr.bound hl hp hs⟩

end FixedOrder

end MHDFourCusp.Terminal.EntranceCell
end

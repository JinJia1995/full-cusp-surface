import MHDFourCusp.ClockVariationStrip
import MHDFourCusp.EntranceRate

/-!
# Uniform compression in time from one perturbed datum

We obtain a signed time derivative on each open strip at every
pressure label, including the actual minimizing label. The envelope
identity then gives the derivative of the minimum itself. The times
τ are still the four plane times.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.CartesianEnergy (Localized SmallData)

def Signed (ε K : ℝ) (i : Family) (v : ℝ) : Prop :=
  |v + ε*i.k| ≤ K*ε^2 ∧ v < -ε*i.k/2

structure Rates (ε ρ K : ℝ) (τ : Family → ℝ) (i : Family) (f : PressureRows.Chart) : Prop where
  labels : ∀ s ∈ interior (Times ε τ i), ∀ y l, |l| < ρ/2 →
    Signed ε K i (PressureRows.D Divergence.dt f.J (event s l y))
  minimum : ∀ s ∈ interior (Times ε τ i), ∀ y,
    Signed ε K i (deriv (minimumCurve f ρ y) s)

theorem rates {A B δ M : ℝ} (hc : Control (limitJet i) δ M)
    (hε : allowance i L ρ * ε^2 + L * ε < δ) (hk : constant i L ρ M * ε < i.k/2)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hv : StrongCompression i τ ρ L A B u (actualChart u w ρ t)) :
    Rates ε ρ (constant i L ρ M) τ i (actualChart u w ρ t) := by
  let f := actualChart u w ρ t
  have hsigned (s : ℝ) (hs : s ∈ interior (Times ε τ i)) (y : Y 2) (l : ℝ)
      (hl : |l| < ρ/2) :
      Signed ε (constant i L ρ M) i (PressureRows.D Divergence.dt f.J (event s l y)) := by
    have hh := rate h g hg hc hε hs hl y
    refine ⟨hh,?_⟩
    unfold f
    linarith only [(abs_le.mp hh).2,mul_lt_mul_of_pos_right hk h.time.pos]
  refine ⟨hsigned,fun s hs y => ?_⟩
  rw [hv.envelope hs y]
  exact hsigned s hs y _ (inner_label g.size.1 (hv.maximum s hs y).1.1)

theorem at_entrance {A B K : ℝ} {f : PressureRows.Chart}
    (hv : StrongCompression i τ ρ L A B u f) (hr : Rates ε ρ K τ i f) (y : Y 2) :
    let s := τ i - ε^50
    let m := ridge f ρ (event s 0 y)
    Signed ε K i (PressureRows.D Divergence.dt f.J (event s m y)) ∧
      Signed ε K i (deriv (minimumCurve f ρ y) s) := by
  have h₀ := hr.minimum _ hv.entrance.1 y
  exact ⟨by rw [← hv.envelope hv.entrance.1 y]; exact h₀,h₀⟩

theorem from_data (hN : 6 ≤ N) (hq : 28 ≤ q) :
    ∃ (D r R ρ L ζ F : ℝ) (p₀ P : ℕ) (C A B K : Family → ℝ),
      0 < D ∧ 0 < r ∧ R ∈ Ioo (0:ℝ) (1/2) ∧ ρ ∈ Ioo (0:ℝ) (R/4) ∧
      0 < L ∧ 0 < ζ ∧ 0 < F ∧ 0 < P ∧ (∀ i, 0 < C i ∧ 0 < A i ∧ 0 < B i ∧ 0 < K i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U τ a x d,
      FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d ∧
      ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
        ∀ i, ∃ w : Reference ε 1 R U τ a x i, PlaneGap ε 1 R ρ L U τ a x i w ∧
          ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
            EntranceStrip N q ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
            StrongCompression i τ ρ L (A i) (B i) u (actualChart u w ρ t) ∧
            Rates ε ρ (K i) τ i (actualChart u w ρ t) := by
  obtain ⟨D,r,R,ρ,L,ζ,F,p₀,P,C,A,B,hD,hr,hR,hρ,hL,hζ,hF,hP,hC,hh⟩ :=
    compression_from_data hN hq
  choose δ M hc using uniform
  let K := fun i => constant i L ρ (M i)
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, allowance i L ρ * ε^2 + L * ε < δ i ∧
      K i * ε < i.k/2 := by
    refine eventually_all.mpr fun i => Filter.Eventually.and ?_ ?_
    · exact ((continuousAt_const.mul (continuousAt_id.pow 2)).add
        (continuousAt_const.mul continuousAt_id)).eventually_lt continuousAt_const
          (by simpa using (hc i).radius)
    exact (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using half_pos i.k_pos)
  refine ⟨D,r,R,ρ,L,ζ,F,p₀,P,C,A,B,K,hD,hr,hR,hρ,hL,hζ,hF,hP,fun i =>
    ⟨(hC i).1,(hC i).2.1,(hC i).2.2,constant_pos i hL hρ.1 (hc i).pos⟩,?_⟩
  filter_upwards [hh,eventually_nhdsWithin_of_eventually_nhds small] with ε he hs
  obtain ⟨T,U,τ,a,x,d,h,hu⟩ := he
  refine ⟨T,U,τ,a,x,d,h,fun ξ loc size div => ?_⟩
  obtain ⟨u,ha,hf⟩ := hu ξ loc size div
  refine ⟨u,ha,fun i => ?_⟩
  obtain ⟨w,hg,t,g,ht,hv⟩ := hf i
  exact ⟨w,hg,t,g,ht,hv,rates (hc i) (hs i).1 (hs i).2 h g hg hv⟩

end MHDFourCusp.Terminal.ClockVariation
end

import MHDFourCusp.LowerMatrixPrefix

/-!
# Fixed normal matrix constants for regular prefixes of length 2 ε⁵⁰

The only estimates assumed inside the prefix concern the unscaled
tube and its second derivatives. The initial face supplies a
quadratic spacing floor and the normalized first derivatives.
Periodicity controls both transverse slopes at all later times.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}

variable {E D₁ : ℝ}

open MHD.PressureWord.LowerMatrix
variable {f : PressureRows.Chart} {v : ℝ → ℝ} {D₂ c : ℝ}


structure PrefixCosts (i : Family) (κ R D D₂ A Λ : ℝ) where
  S : ℝ
  M : ℝ
  H : ℝ
  G : ℝ
  L : ℝ
  ν₀ : ℝ
  Δ : ℝ
  drift : Drift (fixedSelection i).e (rangeSet κ (R+1)) (max D (A+1)) D₂ S
  constants : LowerMatrix.Constants (fixedSelection i).e (rangeSet κ (R+1))
    (max D (A+1)) S (fraction i) Λ M H G L ν₀ Δ

theorem prefix_costs (hr : LowRadius i κ H) (R D D₂ A Λ : ℝ) :
    Nonempty (PrefixCosts i κ R D D₂ A Λ) := by
  obtain ⟨s,hu,_⟩ := hr.toRadius.region (zero_lt_one : 0 < (1:ℝ)) (R+1)
  have he : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  rw [he] at s
  obtain ⟨S,hh⟩ := drift s hu (max D (A+1)) D₂
  obtain ⟨M₁,H₁,G₁,L₁,ν₀,Δ,hc⟩ :=
    LowerMatrix.constants s hu (max D (A+1)) S Λ (fraction_pos i)
  exact ⟨⟨S,M₁,H₁,G₁,L₁,ν₀,Δ,hh,hc⟩⟩

namespace PrefixCosts
variable (k : PrefixCosts i κ R D D₂ A Λ)

def η := LowerMatrix.floor (lower i) k.Δ
def price := LowerMatrix.cost k.M k.L k.η k.ν₀

theorem positive : 0 < k.η := LowerMatrix.floor_pos (lower_pos i) k.constants.plan.width

structure Ready (ψ : ℝ → ℝ) (B : Box) (f : PressureRows.Chart) (ε c : ℝ) : Prop where
  normalized : Normalized B f (rangeSet κ (R+1)) (max D (A+1)) ε
  tube : Tube B f ψ rest κ R D (c * ε)
  bounds : Bounds B f ψ (k.ν₀/ε) (k.Δ*ε^2) (fraction i * ε) k.S
  prepared : LowerMatrix.Prepared B f ψ (k.ν₀/ε) k.G k.L k.H (fraction i * ε) Λ
    (k.η*ε^4) (k.ν₀/ε)
  estimate : UniformBound B f ψ (k.ν₀/ε) (fraction i * ε) k.price ε

theorem prepare (hr : LowRadius i κ H) (hD : 0 < D₂) (he : 0 < ε) (hu : ε ≤ 1)
    (hs : 2 * max D D₂ * ε^49 ≤ 1) (hs' : (1+1/20)*c*2*ε^47 ≤ k.η)
    {ψ : ℝ → ℝ} (hv : LowerMatrix.Profile ψ (k.Δ*ε^2))
    (hf : f.e = branch i ε) (ht : Tube B f v rest κ R D (c * ε))
    (hd : Second B f D₂) (hl : B.stop-B.start ≤ 2*ε^50)
    (ha : NormalFace B f ε R A) (hj : Face B f (lower i)) :
    k.Ready ψ B f ε c := by
  have hz := ha.propagate ht hd he hu hD hs hl
  have p := k.constants.plan
  have hext := exterior ht (lower_pos i) p.width he hj hs' hl
  have hn := (div_pos p.strength he).le
  have hs₁ : Tube B f v rest κ R (max D (A+1)) (c*ε) :=
    ⟨ht.toStrip,ht.rate,ht.close,ht.bounded,
      fun t h z hz i => (ht.derivative t h z hz i).trans (le_max_left _ _),
      ht.upper,ht.falls,ht.narrow⟩
  have h₁ := swap_tube ht hv
  have h₂ := k.drift.bounds hs₁ hf hz (hr.geometry he hf ht hd) hD
    (mul_pos (fraction_pos i) he).le hv hn (p.scale_small he hu)
  have th (s) (hs : s ∈ Icc B.start B.stop) (z) (hz) :=
    p.threshold he k.constants.coeff.large k.constants.test.metric le_rfl hv k.positive
      (hext s hs z hz)
  have h₃ : LowerMatrix.Prepared B f ψ (k.ν₀/ε) k.G k.L k.H (fraction i * ε) Λ
      (k.η*ε^4) (k.ν₀/ε) :=
    ⟨fun s hs z hz => (th s hs z hz).1,fun s hs z hz => (th s hs z hz).2,
      fun _ _ _ _ => p.tiny_m he hu hv _,fun _ _ _ _ => mul_nonneg hn (hv.lower _)⟩
  exact ⟨hz,h₁,h₂,h₃,k.constants.uniform_bound h₁.toStrip h₂ hf he hu ht.upper hz le_rfl
    k.positive h₃⟩

theorem regular (hr : LowRadius i κ H) (hD : 0 < D₂) (c : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ψ, LowerMatrix.Profile ψ (k.Δ*ε^2) ∧
      ∀ (B : Box) (f : PressureRows.Chart) (v : ℝ → ℝ), f.e = branch i ε →
        Tube B f v rest κ R D (c * ε) → Second B f D₂ → B.stop-B.start ≤ 2*ε^50 →
        NormalFace B f ε R A → Face B f (lower i) → k.Ready ψ B f ε c := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one),
    eventually_short_units (max D D₂),eventually_short (lower_pos i) k.constants.plan.width c]
    with ε he hu hs hs'
  obtain ⟨ψ,hψ⟩ := LowerMatrix.profile (mul_pos k.constants.plan.width
    (pow_pos (show 0 < ε from he) 2))
  exact ⟨ψ,hψ,fun _ _ _ => k.prepare hr hD he (le_of_lt hu) hs hs' hψ⟩

end PrefixCosts
end MHDFourCusp.Terminal.EntranceCell
end

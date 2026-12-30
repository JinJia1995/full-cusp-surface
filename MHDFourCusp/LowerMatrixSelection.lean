import MHDFourCusp.LowerMatrixSample

/-!
# Choosing one normal multiplier per family before perturbing the data

Each family has its own fixed positive strength and width. At
amplitude ε their physical values are respectively ν₀/ε and Δ ε².
Neither the primitive nor these constants depend on the time prefix.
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


structure NormalCosts (i : Family) (ρ L κ M Λ : ℝ) where
  A : ℝ
  G : ℝ
  D₁ : ℝ
  M₁ : ℝ
  H₁ : ℝ
  G₁ : ℝ
  L₁ : ℝ
  ν₀ : ℝ
  Δ : ℝ
  constants : LowerMatrix.Constants (fixedSelection i).e (rangeSet κ (stateBound i ρ L κ M))
    D₁ G (fraction i) Λ M₁ H₁ G₁ L₁ ν₀ Δ

theorem choose_normal (hr : LowRadius i κ H) (ρ L E M Λ : ℝ) :
    ∃ k : NormalCosts i ρ L κ M Λ, 0 < k.A ∧ 0 < k.G ∧ 0 < k.D₁ ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), Tested i ρ L E ε k.A k.G k.D₁ := by
  obtain ⟨A,G,D₁,hA,hG,hD,ht⟩ := tested i ρ L E
  obtain ⟨s,hu,_⟩ := hr.toRadius.region (zero_lt_one : 0 < (1:ℝ)) (stateBound i ρ L κ M)
  have he : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  rw [he] at s
  obtain ⟨M₁,H₁,G₁,L₁,ν₀,Δ,hc⟩ := LowerMatrix.constants s hu D₁ G Λ (fraction_pos i)
  exact ⟨⟨A,G,D₁,M₁,H₁,G₁,L₁,ν₀,Δ,hc⟩,hA,hG,hD,ht⟩

namespace NormalCosts
variable (k : NormalCosts i ρ L κ M Λ)

def η := LowerMatrix.floor (lower i) k.Δ
def price := LowerMatrix.cost k.M₁ k.L₁ k.η k.ν₀

theorem positive : 0 < k.η := LowerMatrix.floor_pos (lower_pos i) k.constants.plan.width

theorem profile (he : 0 < ε) : ∃ v, LowerMatrix.Profile v (k.Δ*ε^2) :=
  LowerMatrix.profile (mul_pos k.constants.plan.width (pow_pos he _))

structure Certified (v : ℝ → ℝ) (B : Box) (f : PressureRows.Chart) (ε : ℝ) : Prop where
  normalized : LowerMatrix.Normalized B f (rangeSet κ (stateBound i ρ L κ M)) k.D₁ ε
  tube : Tube B f v rest κ (stateBound i ρ L κ M) k.A (fraction i * ε)
  bounds : Bounds B f v (k.ν₀/ε) (k.Δ*ε^2) (fraction i * ε) k.G
  prepared : LowerMatrix.Prepared B f v (k.ν₀/ε) k.G₁ k.L₁ k.H₁ (fraction i * ε) Λ
    (k.η*ε^4) (k.ν₀/ε)
  estimate : LowerMatrix.UniformBound B f v (k.ν₀/ε) (fraction i * ε) k.price ε

theorem certify (hs : Tested i ρ L E ε k.A k.G k.D₁)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hq : 260 ≤ q) (hE : ∃ Z, Regional.Control ε Z E)
    (hflat : L*ε < (fixedSelection i).r) (hr : LowRadius i κ H) (hM : 0 < M)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B)
    (c : Cell q ρ L κ M K B u w) {v : ℝ → ℝ} (hv : LowerMatrix.Profile v (k.Δ*ε^2)) :
    k.Certified v B (chart u w ρ) ε := by
  obtain ⟨ht,hb⟩ := hs.toSize.bounds h g hg hq hE hflat hr hd hw hf c
  have hn := hs.normalize h g hg hq hE hflat hM hw hf c
  have p := k.constants.plan
  have hj := label_exterior h g hg hw hf p.width
  have he := h.time.pos
  have hu := h.time.small
  have hv' := (div_pos p.strength he).le
  have h₁ := LowerMatrix.swap_tube ht hv
  have h₂ := LowerMatrix.swap_bounds hb hv' (p.scale_small he hu) hv
  have th (s) (hs : s ∈ Icc B.start B.stop) (z) (hz) :=
    p.threshold he k.constants.coeff.large k.constants.test.metric le_rfl hv k.positive (hj s hs z hz)
  have h₃ : LowerMatrix.Prepared B (chart u w ρ) v (k.ν₀/ε) k.G₁ k.L₁ k.H₁ (fraction i * ε) Λ
      (k.η*ε^4) (k.ν₀/ε) :=
    ⟨fun s hs z hz => (th s hs z hz).1,fun s hs z hz => (th s hs z hz).2,
      fun _ _ _ _ => p.tiny_m he hu hv _,fun _ _ _ _ => mul_nonneg hv' (hv.lower _)⟩
  exact ⟨hn,h₁,h₂,h₃,k.constants.uniform_bound h₁.toStrip h₂ rfl he hu ht.upper hn le_rfl
    k.positive h₃⟩

end NormalCosts
end MHDFourCusp.Terminal.EntranceCell
end

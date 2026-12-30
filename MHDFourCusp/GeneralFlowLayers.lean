import MHDFourCusp.TiltedMovingSoftCanonical
import MHDFourCusp.GeneralFlowReady

/-!
# Uniform high derivatives on the moving cells
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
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
open PressureRows (Eigen Chart)
open PressureEnergy (Space)
open CartesianEnergy (bottom)
open MHDFourCusp.Terminal.ClockVariation (cutoff variation_on_parent)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace narrow_incoming restrictFace)
open MeasureTheory

variable {i : Family} {e : Eigen} {K W : Set Q} {t : Point →L[ℝ] ℝ} {Ξ : ClockProfiles}
  {D V ρ d B₀ G₀ L₁ H₁ Λ ν₀ Δ : ℝ} {N n : ℕ}

theorem LayerSetup.fieldCanonical {κ : ℝ} (hκ : 0 < κ) (p : LayerSetup e K W t Ξ D V ρ d N B₀)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hB : 0 ≤ B₀) (plan : LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) (max Λ p.height) ν₀ Δ) (Y E : ℝ)
    (hN : 1 ≤ N) (hD : 0 ≤ D) (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) (hspeed : ∀ u : State, fieldDistance u ≤ r →
      ∀ j, PressureEnergy.axis u j ≤ 7/4)
    (hn : 23 ≤ n) (hnN : n ≤ N) (small : Higher.level N n*n ≤ 1/10) (E₀ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ ζ > (0:ℝ), ∃ H ≥ (0:ℝ),
    ∀ K₀ G : ℝ, RateMargin i ε K₀ G → ∀ ψ, Ξ.Mem ψ →
      (∀ y (s : ℝ), ψ (y + s • dt) = ψ y) → (∀ y (s : ℝ), ψ (y + s • db) = ψ y) →
    ∀ (hw : 0 < Δ*ε^2) (s : ℝ) (hs : 0 ≤ s) (k : Cut) (B : Box) (w : RowBounds),
      let b := entryBox hw hs
      let m := cutMinimum b (k.q.J ∘ k.F)
      Δ*ε^2 ≤ d → s ≤ 2*ε^50 → k.N = N → k.t = t → k.q.e = e.scaled ε →
      k.ν = ν₀/ε → LowerMatrix.Profile k.cut (Δ*ε^2) →
      k.EntryData b B i ψ (Δ*ε^2) ε K₀ G →
      (∀ z ∈ Icc B.lo B.hi, let v := event B.start z
        SmallCoefficient.Low k.q v ε D ∧ fieldDistance (k.q.U v) ≤ r/2 ∧
        ‖(state k.q v).2.1.2‖ ≤ 1/2) →
      k.Regular b → k.CollarJets b Y → w.region = K → w.low = B₀+1 →
      Time.Clock m 0 s (clockFactor i*ε) → b.On (fun x => k.FirstDrift x ε) →
      b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) →
      k.EntryLow b ε B₀ → k.energy b m 0 ≤ E →
      (∀ v ∈ Icc (0:ℝ) s, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
        fieldFloor κ (Δ/2)*ε^4 ≤ k.q.J (k.F (event v z))) →
      ζ ≤ m 0 → (∀ u ∈ Icc (0:ℝ) s, k.UncutMass b ε (m u) u E₀) →
      ∀ z : Cell b, ∀ β : Word, β.length+3 ≤ n →
        ‖jet β (state k.q ∘ k.F) (event s z)‖ ≤ H := by
  obtain ⟨Z,hZ,var⟩ := canonical_variation d
  let a := p.fieldProgram hκ ht hb hy hB plan hZ Y E
  filter_upwards [p.fieldReady hκ ht hb hy hB plan Y E hN hD hd hr hspeed hZ var,
    a.high_jets hn hnN small (le_max_left (0:ℝ) E₀)] with ε ready high
  intro ζ hζ
  obtain ⟨H,hH,all⟩ := high ζ hζ
  refine ⟨H,hH,?_⟩
  intro K₀ G rate ψ mem htime hnormal hw s hs k B w b m width stop len hkt heq hν hcut entry hdata
    reg col wk wu clock drift jets init start floor hm mass
  have cell := ready K₀ G rate ψ mem htime hnormal hw s hs k B w width stop len hkt heq hν hcut entry hdata
    reg col wk wu clock drift jets init start floor
  exact all cell hm (fun u hu => ⟨(mass u hu).1,(mass u hu).2.trans (le_max_right _ _)⟩)
    s (right_mem_Icc.mpr hs)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.LayerSetup.fieldCanonical

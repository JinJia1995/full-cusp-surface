import MHDFourCusp.TiltedCollarRuns
import MHDFourCusp.TiltedCollarFaces
import MHDFourCusp.TiltedRestart27Pencil

/-!
# From the incoming solution to the actual periodic histories

Fix the low comparison and the tilt radius. Choose the minimum pressure
order, then a multiplier and a width. Only now is a physical disk of
this width needed. Both the disk and side estimates are consequences
of the high Cauchy comparison. The low and high comparisons, the old
walls and every new graph below use the very same maximal solution.
-/
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp FullBoundary MHD MHD.Pressure Regional Set Filter Topology ClockVariation
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureEnergy (Box)
open MHD.PressureWord
open MHD.PressureWord.Top.Joint
open MHD.PressureWord.Top.Joint.Fiber (OrderedPencil entranceBudget)
open MHD.PressureWord.Top.Joint.Cut (entryBox)
open MHD.PressureWord.Top.Joint.EntryEnergy (budget budget_nonneg fixed_region)
open Dilation (Measured)

theorem OrderChoice.Setup.histories (p : OrderChoice.Setup) {P : ℝ} (hP : 0 ≤ P) :
    ∃ ρₐ > (0:ℝ), ∀ i : Family, ∀ L R : ℝ, ∀ hL : 1 ≤ L,
    ∃ m₀ : ℕ, 32 ≤ m₀ ∧ ∀ m ≥ m₀, ∃ Δ : ℝ, ∃ hΔ : 0 < Δ,
    ∀ n ≥ m, ∀ A D C : ℝ, 1 ≤ A → 0 ≤ D → 0 ≤ C →
    ∃ E₀ J : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ {N q : ℕ} {F Y Z W X η : ℝ} {p₀ P' : ℕ}
      {τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)},
      p.cell N q ε F p₀ P' T U τ a x d → Greatest u → η ≤ ρₐ →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      Rates ε p.ρ (p.K i) τ i (actualChart u w p.ρ t) →
      let B := box ε (τ i) p.label
      let f := chart u w p.ρ
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
        Y Z p.J (p.O i) p.n₀ A W X B u w →
      SideControl u w p.ρ p.δ Δ η A D C m B →
      Measured B f w 13 L →
      B.On (fun y => ∀ α : Word, α.length ≤ 13 → ‖(jet α (state f) y).2.2‖ ≤ (R+1)*ε^2) →
      OrderedPencil u f B.start i ε P
        (entranceBudget i p.δ Δ E₀ (MHD.PressureWord.Top.Joint.EntryEnergy.budget L R) (p.K i) hΔ (MHD.PressureWord.Top.Joint.EntryEnergy.budget_nonneg hL R))
        (entranceBudget i p.δ Δ E₀ (MHD.PressureWord.Top.Joint.EntryEnergy.budget L R) J hΔ (MHD.PressureWord.Top.Joint.EntryEnergy.budget_nonneg hL R)) B.lo B.hi m := by
  obtain ⟨ρₐ,hρₐ,_,pencils⟩ := Cut.ordered_pencil_from_disks
  refine ⟨ρₐ,hρₐ,?_⟩
  intro i L R hL
  obtain ⟨region,ambient,_⟩ := fixed_region p i
  obtain ⟨r,hr,m₀,hm₀,orders⟩ := pencils i (p.κ i) (p.H i) P (p.spectral i).toRadius hP
    region ambient (zero_le_one.trans p.one) (MHD.PressureWord.Top.Joint.EntryEnergy.budget_nonneg hL R) zero_lt_one p.label
  refine ⟨m₀,hm₀,?_⟩
  intro m hm
  obtain ⟨ν₀,Δ,_,hΔ,_,plan,window⟩ :=
    orders m hm (MHD.PressureWord.Top.Joint.EntryEnergy.budget L R) le_rfl p.δ (p.G i) 1 1 (p.O i) (p.K i) p.label le_rfl le_rfl
  refine ⟨Δ,hΔ,?_⟩
  intro n hn A D C hA hD hC
  have hA₀ := zero_le_one.trans hA
  obtain ⟨E₀,J,ready⟩ := window 1 (collarBudget m A C) D (price i p.ρ)
    (firstCost i p.L p.ρ (p.M i)) zero_lt_one (collarBudget_nonneg m hA₀ hC) hD
    (zero_le_one.trans (price_one i p.ρ))
  refine ⟨E₀,J,?_⟩
  filter_upwards [ready,p.faces i,p.runs_inputs i (show 23 ≤ m by omega) hn hr hA₀ hC Δ P]
    with ε stages face inputs
  intro N q F Y Z W X η p₀ P' τ a x T U d ξ u w t h great hη g hg rates B f cell sides low res
  obtain ⟨hw,cut,profile,make⟩ := stages
  obtain ⟨start,strict,earlier,rate,trace,curve,close⟩ := face h g hg rates cell
  let b := entryBox hw (le_refl 0)
  refine make u B f B.stop (stateBound i p.ρ p.L (p.κ i) (p.M i)+1) (max 1 p.J)
    (w.Φ (B.start,b.lo 0)) (w.Φ (B.start,b.hi 0))
    η great start strict earlier rfl rfl rate trace curve close hη ?_ ?_
  · intro y v hv
    exact sides.endpoints hw (b := b) rfl rfl y y.property v hv
  intro z d₀ hd v hv ψ lapse sub hl c φ atlas T₀ k hT cap _matched germ runs
  exact inputs h g hg (box_fits h.time.pos _ p.label) cell sides low res plan profile
    hw z d₀ hd v hv sub hl c φ T₀ hT cap germ runs

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.histories

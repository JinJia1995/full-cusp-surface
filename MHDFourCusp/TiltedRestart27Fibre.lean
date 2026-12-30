import MHDFourCusp.TiltedRestartedPressurePatch
import MHDFourCusp.TiltedChartWallSection

/-!
# Restart on fixed physical walls without a larger old label cell

The old section used for the finite-energy budget is just the original
cell. The extra pressure margin comes from the physical disks, so the
restarted charts include both old endpoint labels.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter FullBoundary
open PressureRows (Chart)
open Terminal.EntranceCell (Radius branch)
open scoped ContDiff Topology

theorem FixedSection.old_bracket {q : Chart} {u : Divergence.Field}
    {R T : Space → ℝ} {a s k v₁ v₂ c l r W κ ε d : ℝ} {y : FullAtlas.Y 2}
    (cut : FixedSection q u (a+s*k) y v₁ v₂ c l r W κ ε)
    (flat : ∀ x ∈ Icc (l-ε^20) (r+ε^20),
      R (normalPoint x y) = a+s*k ∧ T (normalPoint x y)-R (normalPoint x y) = d) :
    OldRestartBracket u R T q.e.ℓ a s k (normalPoint 0 y)
      (l-ε^20) (r+ε^20) (v₁+c) (v₂+c) d (ε^20/4) (1/2) := by
  have eq : pressureOnLine u q.e.ℓ (a+s*k) (normalPoint 0 y) =
      fun x => q.e.ℓ (u (FullAtlas.event (a+s*k) x y)) := by
    funext x
    rw [pressureOnLine,normalPoint_pressureLine,event_normalPoint]
  refine ⟨cut.margin.width,?_,?_,?_,?_⟩
  · intro x hx
    rw [normalPoint_pressureLine]
    exact flat x hx
  · rw [eq]
    exact cut.margin.leftRoom
  · rw [eq]
    exact cut.margin.rightRoom
  · rw [eq]
    exact cut.margin.derivative

/-- Uniform continuation in the original greatest development. Before
the common restart time is chosen the budget uses only the original
labels and the nominal physical collar. At the old interface we also
retain membership for the closed physical interval. -/
theorem fixed_pressure_fibre :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I : Type} {ε : ℝ} {ξ : PressureEnergy.Space → State}
      (u : Development (MHD.CartesianEnergy.perturbedProblem ε ξ)) (hu : Greatest u)
      (B : PressureEnergy.Box) (c a b d H₀ D₀ l r W m : ℝ)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d)
      (hH₀ : 0 ≤ H₀) (hD₀ : 0 ≤ D₀) (hW : 0 < W)
      (hm : 0 < m) (hband : Icc (c-b) (c+b) ⊆ Icc (l-W) (r+W))
      (R T : I → Space → ℝ) (shape : LocalCutShape R T c a d)
      (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
        ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) α (R i) x‖ ≤ H₀)
      (G : BufferedCoreSection u B R l r W ρ D₀ m 1)
      (n : ℕ) (μ ε₀ : G.CentralLabel → ℝ) (E : ℝ)
      (energy : OldCoreEnergy G.coreGeometry n μ ε₀ E)
      (j : Family) (κ H : ℝ) (hSpec : Radius j κ H) (he : 0 < ε),
      ∃ τ > 0, ∀ i (y : FullAtlas.Y 2), (∀ z, y z ∈ Icc 0 (2*Real.pi)) →
        ∀ k c₀ : ℝ, (G.q i).e = branch j ε → 0 < k → k ≤ 2 →
        FixedSection (G.q i) u.sol (G.a i+G.s i*k) y (B.lo 0) (B.hi 0) c₀ l r W κ ε →
        (∀ x ∈ Icc (l-ε^20) (r+ε^20),
          R i (normalPoint x y) = G.a i+G.s i*k ∧
          T i (normalPoint x y)-R i (normalPoint x y) = d) →
        (∀ x ∈ Icc (l-ε^20) (r+ε^20), FullAtlas.event (G.a i+G.s i*k) x y ∈ u.dom) ∧
        ∀ h ∈ Ioc 0 τ, ∀ v ∈ Icc (B.lo 0) (B.hi 0),
          let t := G.a i+(G.s i+h)*k
          PressureFibre u.dom u.sol (branch j ε) c₀ (l-ε^20) (r+ε^20) (v+c₀)
            (fun x => FullAtlas.event t x y) (FullAtlas.event t v y) := by
  obtain ⟨ρ,hρ,hBall,restart⟩ := uniform_attached_pressure_fibre
  refine ⟨ρ,hρ,hBall,?_⟩
  intro I ε ξ u hu B c a b d H₀ D₀ l r W m ha hab hd hH₀ hD₀ hW hm hband
    R T shape heightWords G n μ ε₀ E energy j κ H hSpec he
  obtain ⟨C₀,hC₀,hCell⟩ := buffered_core_fundamental_trace u B R l r W ρ D₀ m 1 H₀ hm hH₀ hD₀
    G n μ ε₀ E energy shape.cutSmooth heightWords
  obtain ⟨E',hE',g,hDat,_⟩ := fundamental_cut_attach_budget u c a b ρ H₀ C₀ d ha hab hρ.le hBall
    hH₀ hC₀ R T shape heightWords (fun i X y hX hy => by
      have h := abs_le.mp hX
      exact hCell i X y (hband ⟨by linarith only [h.1],by linarith only [h.2]⟩) hy)
  obtain ⟨τ,hτ,hRestart⟩ := restart u hu E' d hE' hd R T g hDat j κ H
    (1/2) (ε^20/4) (l-W/2) (r+W/2) 2 hSpec he (by norm_num) (by positivity) (by norm_num)
  refine ⟨τ,hτ,?_⟩
  intro i y hy k c₀ heq hk hkC cut flat
  constructor
  · intro x hx
    obtain ⟨hl,hr⟩ := cut.range hx
    have hX : x ∈ Icc (l-W) (r+W) := ⟨by linarith only [hl,hW],by linarith only [hr,hW]⟩
    have h := (G.covers_fundamental i x y hX hy).1
    change event (R i (normalPoint x y)) (normalPoint x y) ∈ u.dom at h
    rwa [(flat x hx).1,event_normalPoint] at h
  · have hb := cut.old_bracket flat
    rw [heq] at hb
    have h := hRestart i (G.a i) (G.s i) k y (l-ε^20) (r+ε^20)
      (B.lo 0+c₀) (B.hi 0+c₀) c₀ hk hkC hb cut.range (by
        intro x hx
        dsimp only
        rw [← heq,event_normalPoint]
        exact cut.spectral x hx)
    intro w hw v hv
    simpa only [event_normalPoint,add_sub_cancel_right] using h w hw (v+c₀)
      ⟨add_le_add hv.1 le_rfl,add_le_add hv.2 le_rfl⟩

end MHDFourCusp.MHD.GraphVector.FixedWall
end

#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.fixed_pressure_fibre

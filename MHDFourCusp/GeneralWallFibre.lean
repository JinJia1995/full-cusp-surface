import MHDFourCusp.TiltedRestart27Fibre
import MHDFourCusp.GeneralVectorFibre
import MHDFourCusp.GeneralVectorBudget
import MHDFourCusp.GeneralWallSection

/-!
# Restarting on the closed interval around a variable magnetic state
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter FullBoundary
open PressureRows (Chart)
open Terminal.EntranceCell (Radius branch)
open scoped ContDiff Topology

theorem centered_pressure_fibre {I : Type} {ε ρ : ℝ} {U : State}
      {S₀ : Set State} {datum : Cauchy.Datum} (room : Centered.Room U S₀ ρ)
      (u : Development (Cauchy.problem S₀ datum)) (hu : Greatest u)
      (B : PressureEnergy.Box) (c a b d H₀ D₀ l r W m : ℝ)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d)
      (hH₀ : 0 ≤ H₀) (hD₀ : 0 ≤ D₀) (hW : 0 < W)
      (hm : 0 < m) (hband : Icc (c-b) (c+b) ⊆ Icc (l-W) (r+W))
      (R T : I → Space → ℝ) (shape : LocalCutShape R T c a d)
      (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
        ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) α (R i) x‖ ≤ H₀)
      (G : BufferedCoreSection (General.Slab.enlarge room.ambient u) B R l r W (ρ+dist U rest) D₀ m 1)
      (sharp : ∀ i X (y : FullAtlas.Y 2), X ∈ Icc (l-W) (r+W) →
        (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
        u.sol (graphEvent (R i) (normalPoint X y)) ∈ Metric.closedBall U ρ)
      (n : ℕ) (μ ε₀ : G.CentralLabel → ℝ) (E : ℝ)
      (energy : OldCoreEnergy G.coreGeometry n μ ε₀ E)
      (e : PressureRows.Eigen) (κ : ℝ) (hSpec : Centered.Branch U e κ) (hκ : 0 < κ) (he : 0 < ε) :
      ∃ τ > 0, ∀ i (y : FullAtlas.Y 2), (∀ z, y z ∈ Icc 0 (2*Real.pi)) →
        ∀ k c₀ : ℝ, (G.q i).e = e → 0 < k → k ≤ 2 →
        SectionAt U (G.q i) u.sol (G.a i+G.s i*k) y (B.lo 0) (B.hi 0) c₀ l r W κ ε →
        (∀ x ∈ Icc (l-ε^20) (r+ε^20),
          R i (normalPoint x y) = G.a i+G.s i*k ∧
          T i (normalPoint x y)-R i (normalPoint x y) = d) →
        (∀ x ∈ Icc (l-ε^20) (r+ε^20), FullAtlas.event (G.a i+G.s i*k) x y ∈ u.dom) ∧
        ∀ h ∈ Ioc 0 τ, ∀ v ∈ Icc (B.lo 0) (B.hi 0),
          let t := G.a i+(G.s i+h)*k
          PressureFibre u.dom u.sol e c₀ (l-ε^20) (r+ε^20) (v+c₀)
            (fun x => FullAtlas.event t x y) (FullAtlas.event t v y) := by
  obtain ⟨C₀,hC₀,hCell⟩ := buffered_core_fundamental_trace (General.Slab.enlarge room.ambient u)
    B R l r W (ρ+dist U rest) D₀ m 1 H₀ hm hH₀ hD₀
    G n μ ε₀ E energy shape.cutSmooth heightWords
  obtain ⟨E',hE',g,hDat⟩ := room.budget u c a b H₀ C₀ d ha hab
    hH₀ hC₀ R T shape heightWords (fun i X y hX hy => by
      have h := abs_le.mp hX
      have range : X ∈ Icc (l-W) (r+W) := hband ⟨by linarith only [h.1],by linarith only [h.2]⟩
      obtain ⟨live,_,cost⟩ := hCell i X y range hy
      exact ⟨live,sharp i X y range hy,cost⟩)
  obtain ⟨τ,hτ,hRestart⟩ := room.fibre hu E' d hE' hd R T g hDat e κ
    (1/2) (ε^20/4) (l-W/2) (r+W/2) 2 hSpec hκ (by norm_num) (by positivity) (by norm_num)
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
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.centered_pressure_fibre

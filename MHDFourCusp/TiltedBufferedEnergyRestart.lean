import MHDFourCusp.TiltedBufferedCoreEnergy

/-! Combine the true pressure image, the old physical collars, and
the finite energy on the fixed pulled cell before restarting. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.Chain FullBoundary Set Filter
open PressureWord.Ordinary.CoreTrace
  (clockMap clockMap_graph_position clockMap_smooth clockMap_event uniform_actual_trace_words)
open scoped ContDiff Topology

private abbrev es (j : Fin 3) : Space := Pi.single j 1

theorem buffered_core_fundamental_trace {I : Type} {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum)) (B : PressureEnergy.Box)
    (R : I → Space → ℝ) (l r W ρ D₀ m M H : ℝ)
    (hm : 0 < m) (hH : 0 ≤ H) (hD : 0 ≤ D₀)
    (G : BufferedCoreSection u B R l r W ρ D₀ m M)
    (n : ℕ) (μ ε : G.CentralLabel → ℝ) (E : ℝ) (hEnergy : OldCoreEnergy G.coreGeometry n μ ε E)
    (hR : ∀ i, ContDiff ℝ ∞ (R i))
    (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
      ‖mixed es α (R i) x‖ ≤ H) :
    ∃ C ≥ (0:ℝ), ∀ i X (y : FullAtlas.Y 2), X ∈ Icc (l-W) (r+W) →
      (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
      let x := normalPoint X y
      graphEvent (R i) x ∈ u.dom ∧ u.sol (graphEvent (R i) x) ∈ Metric.closedBall rest ρ ∧
      CutTraceBound u.sol (R i) C x := by
  obtain ⟨S,hi,hp⟩ := old_core_has_samples G.coreGeometry hEnergy
  let O : G.CentralLabel → Datum := fun p y =>
    u.sol (event (S.a p+S.s p*S.lapse p (event (S.s p) y)) y)
  obtain ⟨C,hC,hWords⟩ := uniform_actual_trace_words S.q S.a S.s S.lapse
    S.labelPoint S.phys (fun _ => u.sol) m M hm
    S.lapseSmooth S.lapseNormal S.lapseFlat S.smoothChart S.spacing
    S.positionWords S.stateWords S.mapsTo S.oldField
  obtain ⟨D,hD',hOuter⟩ := uniform_collar_trace_word (E := State) 6 H D₀ hH hD
  have hCoreEq (p : G.CentralLabel) : cutTrace u.sol (R (S.i p)) =ᶠ[𝓝 (S.phys p)] O p := by
    filter_upwards [S.height p] with y hy
    change u.sol (event (R (S.i p) y) y) = O p y
    rw [hy]
  have hCoreSmooth (p : G.CentralLabel) : ContDiffAt ℝ ∞ (O p) (S.phys p) := by
    let κ := clockMap (S.a p) (S.lapse p)
    have hc := clockMap_graph_position (S.q p) (S.a p) (S.lapse p)
      (S.lapseNormal p) (S.labelPoint p)
    rw [S.mapsTo p] at hc
    have he : O p = u.sol ∘ κ ∘ event (S.s p) := by
      funext y
      change O p y = u.sol (clockMap (S.a p) (S.lapse p) (event (S.s p) y))
      rw [clockMap_event]
    have hOld := (S.smoothChart p).physical.congr_of_eventuallyEq (S.oldField p).symm
    change ContDiffAt ℝ ∞ u.sol ((S.q p).graph (κ (S.labelPoint p))) at hOld
    change κ (event (S.s p) (S.phys p)) = _ at hc
    rw [← hc] at hOld
    have hs : ContDiff ℝ ∞ (event (S.s p)) :=
      contDiff_const.add (Cartesian.spatial 2).contDiff
    rw [he]
    exact (hOld.comp _ (clockMap_smooth (S.a p) (S.lapseSmooth p)).contDiffAt).comp _
      hs.contDiffAt
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro i X y hX hy
  obtain ⟨hdom,hball,hor⟩ := G.covers_fundamental i X y hX hy
  let x := normalPoint X y
  refine ⟨hdom,hball,?_⟩
  rcases hor with ⟨hs,hder⟩|⟨p,hp₁,hp₂⟩
  · exact ⟨hs.comp x (graphEvent_smoothAt (hR i).contDiffAt),fun α hα =>
      (hOuter (R i) u.sol x (hR i).contDiffAt hs
        (fun β h₀ hb => heightWords i x β h₀ (hb.trans (by decide))) hder α hα).trans (le_max_right _ _)⟩
  · have ei : S.i p = i := by rw [hi]; exact hp₁
    have ex : S.phys p = x := by rw [hp]; exact hp₂
    have he := hCoreEq p
    change CutTraceBound u.sol (R i) (max C D) x
    rw [← ei, ← ex]
    unfold CutTraceBound
    refine ⟨(hCoreSmooth p).congr_of_eventuallyEq he,?_⟩
    intro α hα
    rw [(Germ.mixed_eventuallyEq es α he).self_of_nhds]
    exact (hWords p α hα).trans (le_max_left _ _)

/-- Uniform finite energy restart on the actual tilted band. The
normal core is covered by physical pressure roots; the required
ordinary exterior information consists of the two regular collars. -/
theorem buffered_core_energy_restart :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I : Type} {datum : Cauchy.Datum}
      (u : Development (Cauchy.problem Ω datum)) (hu : Greatest u)
      (B : PressureEnergy.Box) (c a b d H D₀ δ γ C l r W m M : ℝ)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d)
      (hH : 0 ≤ H) (hD₀ : 0 ≤ D₀) (hδ : 0 < δ) (hγ : 0 < γ) (hC : 0 ≤ C)
      (hm : 0 < m) (hband : Icc (c-b) (c+b) ⊆ Icc (l-W) (r+W))
      (ell : State →L[ℝ] ℝ) (R T : I → Space → ℝ) (geom : LocalCutShape R T c a d)
      (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
        ‖mixed es α (R i) x‖ ≤ H)
      (G : BufferedCoreSection u B R l r W ρ D₀ m M)
      (n : ℕ) (μ ε : G.CentralLabel → ℝ) (E : ℝ) (hEnergy : OldCoreEnergy G.coreGeometry n μ ε E),
      ∃ σ > 0, ∀ (i : I) (a₀ s₀ k : ℝ) (y : Space) (l' r' A B' : ℝ),
        0 < k → k ≤ C →
        OldRestartBracket u.sol (R i) (T i) ell a₀ s₀ k y l' r' A B' d δ γ →
        ∀ h ∈ Ioc 0 σ,
        let p := fun x => event (a₀+(s₀+h)*k) (pressureLine y x)
        let P := pressureOnLine u.sol ell (a₀+(s₀+h)*k) y
        (∀ x ∈ Icc l' r', p x ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol (p x)) ∧
        (∀ x ∈ Ioo l' r', γ/2 ≤ deriv P x) ∧
        ∀ v ∈ Icc A B', ∃! x, x ∈ Ioo l' r' ∧ P x = v := by
  obtain ⟨ρ,hρ,hball,restart⟩ := fundamental_old_pressure_restart
  refine ⟨ρ,hρ,hball,?_⟩
  intro I datum u hu B c a b d H D₀ δ γ C l r W m M ha hab hd hH hD₀ hδ hγ hC
    hm hband ell R T geom heightWords G n μ ε E hEnergy
  obtain ⟨C₀,hC₀,hCell⟩ := buffered_core_fundamental_trace u B R l r W ρ D₀ m M H hm hH hD₀
    G n μ ε E hEnergy geom.cutSmooth heightWords
  apply restart u hu c a b d H C₀ δ γ C ha hab hd hH hC₀ hδ hγ hC ell R T geom heightWords
  intro i X y hX hy
  have hb := abs_le.mp hX
  exact hCell i X y (hband ⟨by linarith only [hb.1],by linarith only [hb.2]⟩) hy

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.buffered_core_fundamental_trace
#print axioms MHDFourCusp.MHD.GraphVector.buffered_core_energy_restart

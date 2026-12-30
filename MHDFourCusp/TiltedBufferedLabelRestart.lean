import MHDFourCusp.TiltedOldBracketFromChart

/-! Restart from actual pressure labels lying strictly inside their
old padded chart. Neither coverage of the physical middle band nor
a physical pressure slope is postulated independently. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullBoundary Set Filter
open PressureWord.Ordinary.CoreTrace (clockMap)
open PressureWord.Top (Cell)
open scoped ContDiff Topology

theorem buffered_label_energy_restart :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I : Type} {datum : Cauchy.Datum}
      (u : Development (Cauchy.problem Ω datum)) (hu : Greatest u)
      (B : PressureEnergy.Box) (c a b d H D₀ δ C l r W m M : ℝ)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d)
      (hH : 0 ≤ H) (hD₀ : 0 ≤ D₀) (hδ : 0 < δ) (hC : 0 ≤ C)
      (hm : 0 < m) (hM : 0 < M) (hband : Icc (c-b) (c+b) ⊆ Icc (l-W) (r+W))
      (ell : State →L[ℝ] ℝ) (R T : I → Space → ℝ) (geom : LocalCutShape R T c a d)
      (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
        ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) α (R i) x‖ ≤ H)
      (G : BufferedCoreSection u B R l r W ρ D₀ m M)
      (n : ℕ) (μ ε : G.CentralLabel → ℝ) (E : ℝ) (hEnergy : OldCoreEnergy G.coreGeometry n μ ε E),
      ∃ σ > 0, ∀ (i : I) (y : FullAtlas.Y 2), (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
        let t := G.s i
        let k := G.g i (event t (normalPoint 0 y))
        let f := fun v => (G.q i).Φ (clockMap (G.a i) (G.g i) (event t (normalPoint v y)))
        ∀ L U A B' c₀,
          ell = (G.q i).e.ℓ → 0 < k → k ≤ C →
          L < U → Icc L U ⊆ Icc (B.lo 0) (B.hi 0) →
          L+c₀ ≤ A-δ → B'+δ ≤ U+c₀ →
          (∀ v ∈ Icc L U, (G.q i).e.ℓ ((G.q i).U
            (clockMap (G.a i) (G.g i) (event t (normalPoint v y)))) = v+c₀) →
          (∀ x ∈ Icc (f L) (f U), l+W < x ∧ x < r-W ∧
            T i (normalPoint x y)-R i (normalPoint x y) = d) →
          ∀ h ∈ Ioc 0 σ,
            let p := fun x => event (G.a i+(t+h)*k) (normalPoint x y)
            let P := fun x => ell (u.sol (p x))
            (∀ x ∈ Icc (f L) (f U), p x ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol (p x)) ∧
            (∀ x ∈ Ioo (f L) (f U), M⁻¹/2 ≤ deriv P x) ∧
            ∀ v ∈ Icc A B', ∃! x, x ∈ Ioo (f L) (f U) ∧ P x = v := by
  obtain ⟨ρ,hρ,hball,restart⟩ := buffered_core_energy_restart
  refine ⟨ρ,hρ,hball,?_⟩
  intro I datum u hu B c a b d H D₀ δ C l r W m M ha hab hd hH hD₀ hδ hC hm hM hband ell
    R T geom heightWords G n μ ε E hEnergy
  obtain ⟨σ,hσ,hstep⟩ := restart u hu B c a b d H D₀ δ M⁻¹ C l r W m M
    ha hab hd hH hD₀ hδ (inv_pos.mpr hM) hC hm hband ell R T geom heightWords G n μ ε E hEnergy
  refine ⟨σ,hσ,?_⟩
  intro i y hy t k f L U A B' c₀ he hk hkC hLU hRange hlow hhigh hlevel hRoof
  let Z (v : ℝ) (hv : v ∈ Icc L U) : Cell B :=
    ⟨normalPoint v y,⟨fun j => Fin.cases (hRange hv).1 (fun j => (G.boxLo j).symm ▸ (hy j).1) j,
      fun j => Fin.cases (hRange hv).2 (fun j => (G.boxHi j).symm ▸ (hy j).2) j⟩⟩
  have hh := old_restart_bracket_from_chart u.sol (G.q i) (R i) (T i)
    (G.a i) t c₀ L U A B' d δ M (G.g i) y hLU (G.gNormal i) hM hlow hhigh
    (fun v hv => G.chart i (Z v hv)) (fun v hv => (G.spacing i (Z v hv)).2)
    (fun v hv => (G.reaches i (Z v hv)).2.2) hlevel
    (fun x hx => ⟨(G.plateau i (normalPoint x y) (hRoof x hx).1 (hRoof x hx).2.1).trans (by
      have H := G.gNormal i (event t (normalPoint 0 y)) x
      rw [section_event_normal_shift t x y, H]),(hRoof x hx).2.2⟩)
  have hb : OldRestartBracket u.sol (R i) (T i) ell (G.a i) t k (normalPoint 0 y)
      (f L) (f U) A B' d δ M⁻¹ := by
    rw [he]
    exact hh
  intro h hh'
  have heq : pressureOnLine u.sol ell (G.a i+(t+h)*k) (normalPoint 0 y) =
      fun x => ell (u.sol (event (G.a i+(t+h)*k) (normalPoint x y))) := by
    funext x
    simp only [pressureOnLine,normalPoint_pressureLine]
  have hs := hstep i (G.a i) t k (normalPoint 0 y) (f L) (f U) A B' hk hkC hb h hh'
  dsimp only at hs ⊢
  rw [heq] at hs
  simpa only [normalPoint_pressureLine] using hs

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.buffered_label_energy_restart

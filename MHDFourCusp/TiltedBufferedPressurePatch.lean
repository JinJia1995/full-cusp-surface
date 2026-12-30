import MHDFourCusp.TiltedRestartedPressurePatch
import MHDFourCusp.TiltedUniformRoofFamily

/-! Join the single-period cut budget, the actual-chart brackets and
the smooth restarted pressure inverse in one finite-energy theorem. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Set Filter FullBoundary
open PressureRows (Chart D db dy Axis pressureX pressureY jetAt)
open PressureWord.Ordinary.CoreTrace (clockMap clockMap_smooth)
open PressureWord.Top (Cell)
open Terminal.EntranceCell (Radius branch)
open scoped ContDiff Topology

/-- Reading the physical pencil at an old pressure root costs only
the exact normal spacing reciprocal. The transverse-to-normal ratio
is the already-controlled pressure graph slope. -/
theorem chart_pencil_room_at_old_root (u : Divergence.Field) (q : Chart)
    (z : Divergence.Point) (h : PressureWord.Smooth q z)
    (hGerm : q.u =ᶠ[𝓝 (q.graph z)] u) (M κ : ℝ)
    (hM : 0 < M) (hκ : 0 ≤ κ) (hJ : q.J z ≤ M)
    (hU : dist (q.U z) rest ≤ κ) (hK : ‖fun j => q.K j z‖ ≤ κ) :
    let p := q.graph z
    M⁻¹ ≤ pressureX q.e.ℓ (jetAt u p) ∧ dist (u p) rest ≤ κ ∧
      ‖pressureY q.e.ℓ (jetAt u p)‖ ≤ κ*pressureX q.e.ℓ (jetAt u p) := by
  let p := q.graph z
  have hjet : jetAt q.u p = jetAt u p := by
    change (q.u p,fderiv ℝ q.u p) = (u p,fderiv ℝ u p)
    rw [hGerm.self_of_nhds,hGerm.fderiv_eq]
  have hX : pressureX q.e.ℓ (jetAt u p) = (q.J z)⁻¹ := by
    rw [← hjet]
    exact q.normalLabel_inv h.valid
  have hpos : 0 < pressureX q.e.ℓ (jetAt u p) := hX.symm ▸ inv_pos.mpr h.valid.positive
  refine ⟨hX.symm ▸ (inv_le_inv₀ hM h.valid.positive).mpr hJ,?_,?_⟩
  · change dist (u p) rest ≤ κ
    rw [← hGerm.self_of_nhds]
    exact hU
  · change ‖pressureY q.e.ℓ (jetAt u p)‖ ≤ κ*pressureX q.e.ℓ (jetAt u p)
    have hκP := mul_nonneg hκ hpos.le
    rw [pi_norm_le_iff_of_nonneg hκP]
    intro j
    have hh := q.graphSlope_eq h.valid (dy j)
    rw [PressureRows.Chart.graphSlope,PressureRows.label_y,zero_sub,sub_zero] at hh
    change -pressureY q.e.ℓ (jetAt q.u p) j / pressureX q.e.ℓ (jetAt q.u p) =
      q.K j z at hh
    rw [hjet] at hh
    have hprod := (div_eq_iff hpos.ne').mp hh
    have he : pressureY q.e.ℓ (jetAt u p) j = -(q.K j z * pressureX q.e.ℓ (jetAt u p)) := by
      linarith only [hprod]
    rw [he,norm_neg,Real.norm_eq_abs,abs_mul,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right
      ((by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j => q.K j z) j :
        |q.K j z| ≤ ‖fun j => q.K j z‖).trans hK) hpos.le

theorem buffered_cut_pressure_fibre :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I : Type} {ε : ℝ} {ξ : PressureEnergy.Space → State}
      (u : Development (MHD.CartesianEnergy.perturbedProblem ε ξ)) (hu : Greatest u)
      (B : PressureEnergy.Box) (c a b d H₀ D₀ δ C l r W m M : ℝ)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d)
      (hH₀ : 0 ≤ H₀) (hD₀ : 0 ≤ D₀) (hδ : 0 < δ) (hC : 0 ≤ C)
      (hm : 0 < m) (hM : 0 < M) (hband : Icc (c-b) (c+b) ⊆ Icc (l-W) (r+W))
      (R T : I → Space → ℝ) (shape : LocalCutShape R T c a d)
      (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
        ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) α (R i) x‖ ≤ H₀)
      (G : BufferedCoreSection u B R l r W ρ D₀ m M)
      (n : ℕ) (μ ε₀ : G.CentralLabel → ℝ) (E : ℝ) (energy : OldCoreEnergy G.coreGeometry n μ ε₀ E)
      (j : Family) (κ H L U : ℝ) (hSpec : Radius j κ H) (he : 0 < ε),
      ∃ τ > 0, ∀ i (y : FullAtlas.Y 2), (∀ k, y k ∈ Icc 0 (2*Real.pi)) →
        let aᵢ := G.a i
        let s := G.s i
        let k := G.g i (event s (normalPoint 0 y))
        let p := fun v => clockMap aᵢ (G.g i) (event s (normalPoint v y))
        let f := fun v => (G.q i).Φ (p v)
        ∀ L₀ U₀ A₀ B₀ c₀,
          (G.q i).e = branch j ε → 0 < k → k ≤ C →
          L₀ < U₀ → Icc L₀ U₀ ⊆ Icc (B.lo 0) (B.hi 0) →
          L₀+c₀ ≤ A₀-δ → B₀+δ ≤ U₀+c₀ →
          (∀ v ∈ Icc L₀ U₀, (G.q i).e.ℓ ((G.q i).U (p v)) = v+c₀ ∧
            dist ((G.q i).U (p v)) rest ≤ κ ∧ ‖fun j => (G.q i).K j (p v)‖ ≤ κ) →
          (∀ x ∈ Icc (f L₀) (f U₀), l+W < x ∧ x < r-W ∧ x ∈ Ioo L U ∧
            T i (normalPoint x y)-R i (normalPoint x y) = d) →
          ∀ h ∈ Ioc 0 τ, ∀ v ∈ Icc A₀ B₀,
            let t := aᵢ+(s+h)*k
            let p' := fun x => event t (normalPoint x y)
            PressureFibre u.dom u.sol (branch j ε) c₀ (f L₀) (f U₀) v p'
              (event t (normalPoint (v-c₀) y)) := by
  obtain ⟨ρ,hρ,hBall,restart⟩ := uniform_attached_pressure_fibre
  refine ⟨ρ,hρ,hBall,?_⟩
  intro I ε ξ u hu B c a b d H₀ D₀ δ C l r W m M ha hab hd hH₀ hD₀ hδ hC
    hm hM hband R T shape heightWords G n μ ε₀ E energy j κ H L U hSpec he
  obtain ⟨C₀,hC₀,hCell⟩ := buffered_core_fundamental_trace u B R l r W ρ D₀ m M H₀ hm hH₀ hD₀
    G n μ ε₀ E energy shape.cutSmooth heightWords
  obtain ⟨E',hE',g,hDat,_⟩ := fundamental_cut_attach_budget u c a b ρ H₀ C₀ d ha hab hρ.le hBall
    hH₀ hC₀ R T shape heightWords (fun i X y hX hy => by
      have h := abs_le.mp hX
      exact hCell i X y (hband ⟨by linarith only [h.1],by linarith only [h.2]⟩) hy)
  obtain ⟨τ,hτ,hRestart⟩ := restart u hu E' d hE' hd R T g hDat j κ H M⁻¹ δ L U C
    hSpec he (inv_pos.mpr hM) hδ hC
  refine ⟨τ,hτ,?_⟩
  intro i y hy aᵢ s k p f L₀ U₀ A₀ B₀ c₀ heq hk hkC hLU hRange hA hB hCore hPlateau
  let Z (v : ℝ) (hv : v ∈ Icc L₀ U₀) : Cell B :=
    ⟨normalPoint v y,⟨fun j => Fin.cases (hRange hv).1 (fun j => (G.boxLo j).symm ▸ (hy j).1) j,
      fun j => Fin.cases (hRange hv).2 (fun j => (G.boxHi j).symm ▸ (hy j).2) j⟩⟩
  have hSm (v : ℝ) (hv : v ∈ Icc L₀ U₀) : PressureWord.Smooth (G.q i) (p v) :=
    G.chart i (Z v hv)
  have hOld (v : ℝ) (hv : v ∈ Icc L₀ U₀) : (G.q i).u =ᶠ[𝓝 ((G.q i).graph (p v))] u.sol :=
    (G.reaches i (Z v hv)).2.2
  have hUpper (v : ℝ) (hv : v ∈ Icc L₀ U₀) : (G.q i).J (p v) ≤ M :=
    (G.spacing i (Z v hv)).2
  have hb := old_restart_bracket_from_chart u.sol (G.q i) (R i) (T i) aᵢ s c₀
    L₀ U₀ A₀ B₀ d δ M (G.g i) y hLU (G.gNormal i) hM hA hB hSm hUpper hOld
      (fun v hv => (hCore v hv).1) (fun x hx => by
        obtain ⟨hl,hr,_,hd⟩ := hPlateau x hx
        refine ⟨(G.plateau i (normalPoint x y) hl hr).trans ?_,hd⟩
        change aᵢ+s*G.g i (event s (normalPoint x y)) = aᵢ+s*k
        rw [section_event_normal_shift s x y,G.gNormal])
  have hb' : OldRestartBracket u.sol (R i) (T i) (branch j ε).ℓ aᵢ s k (normalPoint 0 y)
      (f L₀) (f U₀) A₀ B₀ d δ M⁻¹ := by
    rw [← heq]
    exact hb
  apply hRestart i aᵢ s k y (f L₀) (f U₀) A₀ B₀ c₀ hk hkC hb'
    (fun x hx => (hPlateau x hx).2.2.1)
  intro x hx
  have hcont : ContinuousOn f (Icc L₀ U₀) := by
    intro v hv
    have hc : Continuous (fun x => event s (normalPoint x y)) := by
      simp only [event_normalPoint]
      exact FullAtlas.continuous_event continuous_const continuous_id continuous_const
    exact (ContinuousAt.comp (g := (G.q i).Φ) (f := p)
      (hSm v hv).graph.continuousAt (((clockMap_smooth aᵢ (G.gSmooth i)).continuous.comp hc).continuousAt)).continuousWithinAt
  obtain ⟨v,hv,hx'⟩ := intermediate_value_Icc hLU.le hcont hx
  have he : (G.q i).graph (p v) = event (aᵢ+s*k) (normalPoint x y) := by
    have h := section_chart_graph (G.q i) aᵢ (G.g i) s v y (G.gNormal i)
    change (G.q i).graph (p v) = event (aᵢ+s*k) (normalPoint (f v) y) at h
    rw [hx'] at h
    exact h
  have room := chart_pencil_room_at_old_root u.sol (G.q i) (p v) (hSm v hv)
    (hOld v hv) M κ hM hSpec.pos.le (hUpper v hv) (hCore v hv).2.1 (hCore v hv).2.2
  dsimp only at room
  rwa [he,heq] at room

/-- The original open-bracket interface, obtained by forgetting the physical walls. -/
theorem buffered_cut_smooth_pressure_restart :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I : Type} {ε : ℝ} {ξ : PressureEnergy.Space → State}
      (u : Development (MHD.CartesianEnergy.perturbedProblem ε ξ)) (hu : Greatest u)
      (B : PressureEnergy.Box) (c a b d H₀ D₀ δ C l r W m M : ℝ)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d)
      (hH₀ : 0 ≤ H₀) (hD₀ : 0 ≤ D₀) (hδ : 0 < δ) (hC : 0 ≤ C)
      (hm : 0 < m) (hM : 0 < M) (hband : Icc (c-b) (c+b) ⊆ Icc (l-W) (r+W))
      (R T : I → Space → ℝ) (shape : LocalCutShape R T c a d)
      (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
        ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) α (R i) x‖ ≤ H₀)
      (G : BufferedCoreSection u B R l r W ρ D₀ m M)
      (n : ℕ) (μ ε₀ : G.CentralLabel → ℝ) (E : ℝ) (energy : OldCoreEnergy G.coreGeometry n μ ε₀ E)
      (j : Family) (κ H L U : ℝ) (hSpec : Radius j κ H) (he : 0 < ε),
      ∃ τ > 0, ∀ i (y : FullAtlas.Y 2), (∀ k, y k ∈ Icc 0 (2*Real.pi)) →
        let aᵢ := G.a i
        let s := G.s i
        let k := G.g i (event s (normalPoint 0 y))
        let p := fun v => clockMap aᵢ (G.g i) (event s (normalPoint v y))
        let f := fun v => (G.q i).Φ (p v)
        ∀ L₀ U₀ A₀ B₀ c₀,
          (G.q i).e = branch j ε → 0 < k → k ≤ C →
          L₀ < U₀ → Icc L₀ U₀ ⊆ Icc (B.lo 0) (B.hi 0) →
          L₀+c₀ ≤ A₀-δ → B₀+δ ≤ U₀+c₀ →
          (∀ v ∈ Icc L₀ U₀, (G.q i).e.ℓ ((G.q i).U (p v)) = v+c₀ ∧
            dist ((G.q i).U (p v)) rest ≤ κ ∧ ‖fun j => (G.q i).K j (p v)‖ ≤ κ) →
          (∀ x ∈ Icc (f L₀) (f U₀), l+W < x ∧ x < r-W ∧ x ∈ Ioo L U ∧
            T i (normalPoint x y)-R i (normalPoint x y) = d) →
          ∀ h ∈ Ioc 0 τ, ∀ v ∈ Icc A₀ B₀,
            let t := aᵢ+(s+h)*k
            let p' := fun x => event t (normalPoint x y)
            (∃! x, x ∈ Ioo (f L₀) (f U₀) ∧ (branch j ε).ℓ (u.sol (p' x)) = v) ∧
            ∀ x ∈ Ioo (f L₀) (f U₀), (branch j ε).ℓ (u.sol (p' x)) = v →
              ∃ φ : Divergence.Scalar, let q := Chart.mk u.sol φ (branch j ε)
                let z := event t (normalPoint (v-c₀) y)
                q.Patch c₀ (p' x) ∧ PressureWord.Smooth q z ∧ q.graph z = p' x := by
  obtain ⟨ρ,hρ,hBall,restart⟩ := buffered_cut_pressure_fibre
  refine ⟨ρ,hρ,hBall,?_⟩
  intro I ε ξ u hu B c a b d H₀ D₀ δ C l r W m M ha hab hd hH₀ hD₀ hδ hC
    hm hM hband R T shape heightWords G n μ ε₀ E energy j κ H L U hSpec he
  obtain ⟨τ,hτ,h⟩ := restart u hu B c a b d H₀ D₀ δ C l r W m M ha hab hd
    hH₀ hD₀ hδ hC hm hM hband R T shape heightWords G n μ ε₀ E energy j κ H L U hSpec he
  refine ⟨τ,hτ,?_⟩
  intro i y hy aᵢ s k p f L₀ U₀ A₀ B₀ c₀ heq hk hkC hLU hRange hA hB hCore hPlateau w hw v hv
  have fibre := h i y hy L₀ U₀ A₀ B₀ c₀ heq hk hkC hLU hRange hA hB hCore hPlateau w hw v hv
  exact ⟨fibre.roots,fibre.charts⟩

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.chart_pencil_room_at_old_root
#print axioms MHDFourCusp.MHD.GraphVector.buffered_cut_smooth_pressure_restart
#print axioms MHDFourCusp.MHD.GraphVector.buffered_cut_pressure_fibre

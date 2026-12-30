import MHDFourCusp.TiltedJointCanonicalCenter
import MHDFourCusp.GeneralFlowCanonical

/-!
# Propagation from the initial cell with a variable rate reserve
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event)
open PressureRows (Chart Axis dy db Eigen)
open Divergence (dt)
open LowerMaterial
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace narrow_incoming restrictFace)
open scoped ContDiff

abbrev CenterAtWidth (κ : ℝ) (i : Family) (e : Eigen) (K : Set Q)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (D V ρ r d : ℝ) (N : ℕ) : Prop :=
    ∀ B₀ : ℝ, V ≤ B₀ →
    ∃ w : RowBounds, w.e = e ∧ w.region = K ∧ w.low = B₀+1 ∧
    ∀ (δ G₀ L₁ H₁ Λ : ℝ), 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ 0 < Δ ∧ 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) Λ ν₀ Δ ∧
    ∀ (M L E Y : ℝ), 0 < E → 0 ≤ Y → ∃ Q₀ : ℝ,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hr : 0 < Δ*ε^2,
    ∃ cut, LowerMatrix.Profile cut (Δ*ε^2) ∧
    ∀ (K₀ G : ℝ), RateMargin i ε K₀ G → ∀ ψ, Ξ.Mem ψ →
      (∀ δ ≤ d, ∀ z ∈ CartesianEnergy.cell δ, |ψ (event 0 z)| ≤ G) →
      (∀ y (s : ℝ), ψ (y + s • dt) = ψ y) →
      (∀ y (s : ℝ), ψ (y + s • db) = ψ y) →
      (∀ j : Axis, Function.Periodic ψ ((2*Real.pi) • dy j)) →
    ∀ (B : Box) (q : Chart) (s : ℝ) (hs : 0 ≤ s) (r₁ r₂ : ℝ),
      let k := canonicalCut q B t ψ cut N ν₀ ε
      let b := entryBox hr hs
      let m := cutMinimum b (q.J ∘ k.F)
      q.e = e.scaled ε → ReadyFace i B q d ε K₀ → FieldTrace κ i B q ε r₁ r₂ →
      (∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) →
      (∀ j : Axis, Function.Periodic q.u ((2*Real.pi) • dy j)) →
      (∀ z ∈ Icc B.lo B.hi, let p := event B.start z
        SmallCoefficient.Low q p ε D ∧ fieldDistance (q.U p) ≤ r/2 ∧ ‖(state q p).2.1.2‖ ≤ 1/2) →
      b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth q (k.F y)) →
      k.CenterTest b K ε M L →
      k.CollarJets b Y → k.SpatialTest b ε ρ (V+1) →
      (∀ z : Cell b, Metric.closedBall (LowerMatrix.normalized ε (state q (event B.start z)))
        (ε^4) ⊆ K) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 2 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ V) →
      (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ B₀) →
      k.energy b m 0 ≤ E →
      b.On (k.AtPoint ε M L) ∧ m 0 = μ B q B.start ∧ s ≤ 2*ε^50 ∧ Time.Clock m 0 s (clockFactor i*ε) ∧
      b.On (fun x => k.FirstDrift x ε) ∧
      b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) ∧
      ∀ v ∈ Icc 0 s, k.energy b m v < 4*E ∧
        k.energy b m v + (∫ u in (0:ℝ)..v, b.mass (k.dissipation m (clockFactor i*ε)) u) ≤
          2*(k.energy b m 0 + Q₀*ε^45)

/-- The order threshold uses only an upper bound for the aperture.
The actual parent cell can be chosen after the order. -/
theorem canonical_center_family_fields_on_subcells {κ : ℝ} (hκ : 0 < κ) (i : Family) (e : Eigen) {K W : Set Q}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) {D V ρ d₀ : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd₀ : 0 < d₀) :
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ d > (0:ℝ), d ≤ d₀ →
      CenterAtWidth κ i e K t Ξ D V ρ r d N := by
  obtain ⟨r,hr,n,hn,cal⟩ := canonical_positive_family_fields_on_subcells hκ i e t Ξ reg hΩ ht hb hy
    hD hV hρ hd₀
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN d hd hd' B₀ hB
  obtain ⟨w,we,wK,wu,prices⟩ := cal N hN d hd hd' B₀ hB
  refine ⟨w,we,wK,wu,?_⟩
  intro δ G₀ L₁ H₁ Λ hδ hL₁ hH₁
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,win⟩ := prices δ G₀ L₁ H₁ Λ hδ hL₁ hH₁
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro M L E Y hE hY
  obtain ⟨Q₀,pos⟩ := win M L E Y hE hY
  refine ⟨Q₀,?_⟩
  filter_upwards [pos,narrow_fields hκ i hΔ hd,center_margin i 2 V]
    with ε build narrow margin
  obtain ⟨hw,cut,hcut,positive⟩ := build
  obtain ⟨_,restrict⟩ := narrow
  obtain ⟨he,hsmall,hsize',htiny⟩ := margin
  refine ⟨hw,cut,hcut,?_⟩
  intro K₀ G rate ψ mem hG htime hnormal hper B q s hs r₁ r₂ k b m heq ready trace hΦ hu hdata hchart test collar spatial
    region two initial start
  obtain ⟨sub,_,face,_⟩ := restrict B q r₁ r₂ K₀ ready trace
  have width : Δ*ε^2 ≤ d := by
    have ht' := (sub (right_mem_Icc.mpr (restrictFace B hw).sides)).2 0
    rw [face.right,ready.right,CartesianEnergy.top_zero,CartesianEnergy.top_zero] at ht'
    exact ht'
  have hψ := mem.smooth
  have fixed := fun x => invariant_derivative ψ x dt (hψ.differentiable (by simp) x) (htime x)
  have entry : k.EntryData b (restrictFace B hw) i ψ (Δ*ε^2) ε K₀ G :=
    EntryData.of_ready hw hs face ht hb hy rfl rfl hψ fixed (hG _ width) hchart
  have onPrefix (u) (h : u ∈ Icc 0 s) (point : (entryBox hw h.1).On (k.AtPoint ε M L)) := by
    have inc := Icc_subset_Icc_right (a := (0:ℝ)) h.2
    exact positive K₀ G rate ψ mem hG htime hnormal hper B q u h.1 r₁ r₂ heq ready trace hΦ hu hdata (fun v hv => hchart v (inc hv))
      point (fun v hv => collar v (inc hv)) (fun v hv => spatial v (inc hv)) region two initial start
  have hrate : ((1+G)*K₀ + G*i.k)*ε^2 + 2*ε^4 ≤ ε*i.k := by
    have hpow : ε^4 ≤ ε^2 := pow_le_pow_of_le_one he.1.le he.2 (by decide)
    linarith only [hpow,htiny,rate.tilted,pow_pos he.1 5,mul_pos he.1 i.k_pos]
  have point := entry.atPoint_of_test he hV hsmall hsize' hrate test region two (by
    intro u h hp
    have obtained := onPrefix u h hp
    exact ⟨obtained.2.1,obtained.2.2.2.1⟩)
  exact ⟨point,onPrefix s (right_mem_Icc.mpr hs) point⟩

/-- Specialization to a fixed aperture. -/
theorem canonical_center_family_fields {κ : ℝ} (hκ : 0 < κ) (i : Family) (e : Eigen) {K W : Set Q}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) {D V ρ d : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd : 0 < d) :
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, CenterAtWidth κ i e K t Ξ D V ρ r d N := by
  obtain ⟨r,hr,n,hn,choose⟩ := canonical_center_family_fields_on_subcells hκ i e t Ξ reg hΩ ht hb hy hD hV hρ hd
  exact ⟨r,hr,n,hn,fun N hN => choose N hN d hd le_rfl⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_center_family_fields_on_subcells
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.canonical_center_family_fields

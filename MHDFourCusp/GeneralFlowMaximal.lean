import MHDFourCusp.GeneralFlowBudget

/-!
# The maximal pressure history on the physical solution with variable entrance data
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open FullBoundary (Problem Development Greatest)
open PressureRows (Axis Eigen Chart db dy)
open PressureEnergy (Box event)
open Divergence (dt)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open MHDFourCusp.Terminal (lower lower_pos)
open MHDFourCusp.Terminal.EntranceCell.Compression
  (ReadyFace physicalPrefixes restrictFace narrow_incoming)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted
  (Lapse atlas position maximal_of_physical progress_of_patches)
open Linearized (timingData)
open scoped ContDiff

set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 260000

abbrev MaximalAtWidth {κ : ℝ} (hκ : 0 < κ) (i : Family) (e : Eigen) (K : Set Q)
    (Ξ : ClockProfiles) (D : ℝ) {V : ℝ} (hV : 0 ≤ V) (ρ r d : ℝ) (N : ℕ) : Prop :=
    ∀ m₀ : ℕ, 23 ≤ m₀ → m₀ ≤ N →
    Higher.level N m₀*m₀ ≤ 1/10 → ∀ B₀ : ℝ, ∀ hB : V ≤ B₀,
    ∀ (δ G₀ L₁ H₁ Λ : ℝ), 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ ∃ hΔ : 0 < Δ, 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) Λ ν₀ Δ ∧
    ∀ (E Y : ℝ), 0 < E → 0 ≤ Y →
    ∃ E₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hw : 0 < Δ*ε^2,
    ∃ cut, LowerMatrix.Profile cut (Δ*ε^2) ∧ ∃ H₀ ≥ (0:ℝ),
    ∀ (K₀ G : ℝ), RateMargin i ε K₀ G → ∀ ψ, Ξ.Mem ψ →
      (∀ δ ≤ d, ∀ z ∈ CartesianEnergy.cell δ, |ψ (event 0 z)| ≤ G) →
    (∀ y (s : ℝ), ψ (y + s • dt) = ψ y) →
    (∀ y (s : ℝ), ψ (y + s • db) = ψ y) →
    (∀ j : Axis, Function.Periodic ψ ((2*Real.pi) • dy j)) →
    ∀ {P : Problem 2 State} (u : Development P) (B : Box) (q : Chart) (v r₁ r₂ : ℝ),
      Greatest u → 0 < B.start → B.start < v → v ∈ physicalPrefixes P B q →
      q.e = e.scaled ε → ReadyFace i B q d ε K₀ → FieldTrace κ i B q ε r₁ r₂ →
      (∀ z ∈ Icc B.lo B.hi, κ ≤ Hierarchy.curvature q (event B.start z)) →
      let b := entryBox hw (le_refl 0)
      let g := lowerLapse ψ ε
      let make := fun φ => canonicalCut (position q φ) B (Cartesian.time 2) ψ cut N ν₀ ε
      ∃ (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (hg : Lapse B g) (c : ℝ) (φ : Point → ℝ),
        let A := atlas q u.dom u.sol c sub hg
        let T := sSup (A.times (2*ε^50))
        let k := make φ
        let m := cutMinimum b (k.q.J ∘ k.F)
        ∃ hT : 0 < T, T ≤ 2*ε^50 ∧ MatchesFace B q B k.q ∧
          (∀ z ∈ Icc B.lo B.hi, φ =ᶠ[𝓝 (event B.start z)] q.Φ) ∧
          (∀ s ∈ Ico 0 T, A.Runs φ s) ∧
          (k.FieldInputs B hw hT K ε r D V ρ B₀ E Y →
           (T ≤ (51/49)*ε^50 → ∀ j > (0:ℝ), (∀ s ∈ Ico 0 T, j ≤ m s) →
             k.RestartMass b ε T →
             (∀ s ∈ Ico 0 T, ∀ z : Cell b, k.q.J (k.F (event s z)) ≤ 1 ∧
               ‖state k.q (k.F (event s z)) - state k.q (event B.start z)‖ ≤ ε^5) →
             ∃ τ > (0:ℝ), ∀ᶠ s in 𝓝[<] T, A.Patch φ s (s+τ)) →
           (∀ J₀ : ℝ, J₀ = (1+G)*K₀ + G*i.k ∨ (ψ = 0 ∧ J₀ = K₀) →
             ∀ α : Cell b → ℝ, (∀ y : Cell b, k.g (event 0 y) = α y) →
             ∃ t : Fiber.Trial u q B.start i ε α
                 (Fiber.fieldBudget hκ d Δ E₀ B₀ J₀ hΔ (hV.trans hB)),
               t.q = k.q ∧ t.F = k.F ∧ t.T = T ∧ t.N = k.N ∧ t.S = A.times (2*ε^50)) ∧
           HighField b.lo b.hi k.q k.F ε T m₀ H₀ ∧
           ∃ G : Cell b → ℝ, LastSpacing i ε 0 T (cutLevel b (k.q.J ∘ k.F)) m G ∧
             Fiber.Dynamics u k.q k.F T G i ε (B₀+1))

/-- The order threshold uses only an upper bound for the aperture.
The actual parent cell can be chosen after the order. -/
theorem maximal_high_fields_on_subcells {κ : ℝ} (hκ : 0 < κ) (i : Family) (e : Eigen) {K W : Set Q}
    (Ξ : ClockProfiles) {D V ρ d₀ : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd₀ : 0 < d₀) :
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ d > (0:ℝ), d ≤ d₀ →
      MaximalAtWidth hκ i e K Ξ D hV ρ r d N := by
  obtain ⟨r,hr,n,hn,prices⟩ := maximal_paid_fields_on_subcells hκ i e Ξ reg hΩ hD hV hρ hd₀
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN d hd hd' m₀ hm₀ hmN small B₀ hB δ G₀ L₁ H₁ Λ hδ hL hH
  obtain ⟨ν,Δ,hν,hΔ,size,plan,window⟩ :=
    prices N hN d hd hd' m₀ hm₀ hmN small B₀ hB δ G₀ L₁ H₁ Λ hδ hL hH
  refine ⟨ν,Δ,hν,hΔ,size,plan,?_⟩
  intro E Y hE hY
  obtain ⟨E₀,run⟩ := window E Y hE hY
  refine ⟨E₀,?_⟩
  filter_upwards [run] with ε build
  obtain ⟨hw,cut,profile,H,hH,all⟩ := build
  refine ⟨hw,cut,profile,H,hH,?_⟩
  intro K₀ G rate ψ mem hG ht hn hp P u B q v r₁ r₂ hu hs hv phys eq ready tr bend
  obtain ⟨sub,hg,c,φ,hT,short,m,germ,runs,finish⟩ :=
    all K₀ G rate ψ mem hG ht hn hp u B q v r₁ r₂ hu hs hv phys eq ready tr bend
  refine ⟨sub,hg,c,φ,hT,short,m,germ,runs,?_⟩
  intro raw restart
  exact (finish raw restart).2.2.2

/-- Specialization to a fixed aperture. -/
theorem maximal_high_fields {κ : ℝ} (hκ : 0 < κ) (i : Family) (e : Eigen) {K W : Set Q}
    (Ξ : ClockProfiles) {D V ρ d : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd : 0 < d) :
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, MaximalAtWidth hκ i e K Ξ D hV ρ r d N := by
  obtain ⟨r,hr,n,hn,choose⟩ := maximal_high_fields_on_subcells hκ i e Ξ reg hΩ hD hV hρ hd
  exact ⟨r,hr,n,hn,fun N hN => choose N hN d hd le_rfl⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.maximal_high_fields_on_subcells
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.maximal_high_fields

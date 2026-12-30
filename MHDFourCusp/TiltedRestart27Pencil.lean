import MHDFourCusp.TiltedRestart27Maximal
import MHDFourCusp.TiltedJointMaximalSheet
import MHDFourCusp.TiltedOrderedPencil
import MHDFourCusp.TiltedChartUniformClock

/-!
# A common open pencil of real trials

The flat bound on the incoming rate is the original K₀, irrespective
of the size of the tilted pencil. Its energy and width are selected
after the slope radius. The two physical disks can be shared by all
members of the pencil, including the flat member.
-/
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open FullBoundary (Development Greatest)
open Cartesian (time spaceProj)
open FullCover (Angles Slope)
open PressureRows (Chart Axis dy)
open PressureEnergy (Box event)
open GraphVector (StrictTraceBall)
open Fiber (torusProfile torusProfile_flat torus_sheet_clock_of_slope torus_profile_slope_bound
  OrderedPencil OpenPencil Trial entranceBudget offset)
open Collar (Interior foot)
open MHDFourCusp.Terminal (fixedSelection)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace PressureTrace Radius branch physical)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace physicalPrefixes)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (Lapse atlas position)
open Linearized (timingData)
open scoped ContDiff

theorem ordered_pencil_from_disks :
    ∃ ρₐ > (0:ℝ), StrictTraceBall ρₐ ∧
    ∀ (i : Family) (κ H P : ℝ), Radius i κ H → 0 ≤ P → ∀ {K W : Set Q} {D V ρ d : ℝ},
    NormalRows.Region (symbols (fixedSelection i).e) K W → (∀ z ∈ K, z.1 ∈ Ω) →
    0 ≤ D → ∀ hV : 0 ≤ V, 0 < ρ → 0 < d →
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ B₀ : ℝ, ∀ hB : V ≤ B₀,
    ∀ (δ G₀ L₁ H₁ Λ K₀ : ℝ), 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ ∃ hΔ : 0 < Δ, 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) Λ ν₀ Δ ∧
    ∀ (E Y A D₁ C : ℝ), 0 < E → 0 ≤ Y → 0 ≤ A → 0 ≤ D₁ →
    ∃ E₀ J : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hw : 0 < Δ*ε^2,
    ∃ cut, LowerMatrix.Profile cut (Δ*ε^2) ∧
    ∀ {ξ : PressureEnergy.Space → State}
      (u : Development (MHD.CartesianEnergy.perturbedProblem ε ξ))
      (B : Box) (q : Chart) (v r₁ r₂ l₀ r₀ η : ℝ),
      Greatest u → 0 < B.start → B.start < v →
      v ∈ physicalPrefixes (MHD.CartesianEnergy.perturbedProblem ε ξ) B q →
      q.u = MHDFourCusp.Terminal.EntranceCell.physical u → q.e = branch i ε →
      ReadyFace i B q d ε K₀ → PressureTrace i B q ε r₁ r₂ →
      (∀ z ∈ Icc B.lo B.hi, (timingData i).curvature/2 ≤ Hierarchy.curvature q (event B.start z)) →
      (∀ z ∈ Icc B.lo B.hi, dist (q.args (event B.start z)) (MHD.rest,0) ≤ C*ε) →
      η ≤ ρₐ →
      let b := entryBox hw (le_refl 0)
      (∀ z : Cell b, ∀ w, (z.val 0 = b.lo 0 ∧ w = l₀) ∨ (z.val 0 = b.hi 0 ∧ w = r₀) →
        |q.Φ (event B.start z)-w| ≤ D₁*ε^26 ∧
        Interior u q.u B.start (ε^8/4) (6*ε^50) ε A (2*N+1) (foot q B.start z) ∧
        ∀ p, B.start ≤ time 2 p → time 2 p-B.start ≤ 6*ε^50 →
          ‖spaceProj 2 p-foot q B.start z‖ ≤ ε^8/4 → q.u p ∈ Metric.ball MHD.rest η) →
      (∀ z₀ : Angles, ∀ d₀ ≤ P, ∀ w : FullCover.Slope, ‖w‖ ≤ d₀ →
        let ψ := torusProfile z₀ d₀ w
        let g := lowerLapse ψ ε
        ∀ (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (hg : Lapse B g) (c : ℝ) (φ : Point → ℝ),
          let A := atlas q u.dom u.sol c sub hg
          let T := sSup (A.times (2*ε^50))
          let k := canonicalCut (position q φ) B (Cartesian.time 2) ψ cut N ν₀ ε
          ∀ hT : 0 < T, T ≤ 2*ε^50 → MatchesFace B q B k.q →
            (∀ z ∈ Icc B.lo B.hi, φ =ᶠ[𝓝 (event B.start z)] q.Φ) →
            (∀ s ∈ Ico 0 T, A.Runs φ s) → k.PrefixInputs B hw hT K ε r D V ρ B₀ E Y) →
      OrderedPencil u q B.start i ε P (entranceBudget i d Δ E₀ B₀ K₀ hΔ (hV.trans hB))
        (entranceBudget i d Δ E₀ B₀ J hΔ (hV.trans hB)) B.lo B.hi N := by
  obtain ⟨ρₐ,hρₐ,safe,attach⟩ := maximal_cusp_from_disks
  refine ⟨ρₐ,hρₐ,safe,?_⟩
  intro i κ H P spec hP K W D V ρ d reg hΩ hD hV hρ hd
  obtain ⟨r,hr,n,hn,price⟩ := attach i κ H P spec reg hΩ hD hV hρ hd
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,window⟩ :=
    price N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro E Y A D₁ C hE hY hA hD₁
  obtain ⟨E₀,J,common⟩ := window E Y A D₁ C hE hY hA hD₁
  refine ⟨E₀,J,?_⟩
  filter_upwards [common,self_mem_nhdsWithin] with ε result he
  change 0 < ε at he
  obtain ⟨hw,cut,profile,solve⟩ := result
  refine ⟨hw,cut,profile,?_⟩
  intro ξ u B q v r₁ r₂ l₀ r₀ η hu ht₀ hv hp hphys heq ready trace curve start hη b ends supply
  have all := solve u B q v r₁ r₂ l₀ r₀ η hu ht₀ hv hp hphys heq ready trace curve start hη ends
  have run (z : Angles) (d' : ℝ) (hd' : d' ≤ P) (w : FullCover.Slope) (hw' : ‖w‖ ≤ d')
      (J₀ : ℝ) (fee : J₀ = J ∨ (torusProfile z d' w = 0 ∧ J₀ = K₀))
      (α : Cell b → ℝ) (clock : ∀ y : Cell b, lowerLapse (torusProfile z d' w) ε
        (event 0 y) = α y) :
      Icc b.lo b.hi ⊆ Icc B.lo B.hi ∧
      ∃ t : Trial u q B.start i ε α (entranceBudget i d Δ E₀ B₀ J₀ hΔ (hV.trans hB)),
        t.N = N ∧ ∀ j : Axis, Function.Periodic t.q.Φ ((2*Real.pi) • dy j) := by
    obtain ⟨sub,hg,c,φ,hT,cap,matched,germ,runs,finish⟩ := all z d' hd' w hw'
    have raw := supply z d' hd' w hw' sub hg c φ hT cap matched germ runs
    obtain ⟨t,tq,_,_,tn,_⟩ := (finish raw).1 J₀ fee α clock
    refine ⟨sub,t,tn,?_⟩
    intro j
    have shift : B.shift j = (2*Real.pi) • dy j := by
      rw [Box.shift,ready.right,ready.left,CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
      rfl
    rw [tq,← shift]
    change Function.Periodic φ (B.shift j)
    exact (runs 0 ⟨le_rfl,hT⟩).periodic j
  obtain ⟨sub,flat⟩ := run 0 0 hP 0 (by simp) K₀ (Or.inr ⟨torusProfile_flat _,rfl⟩)
    (fun _ => 1) (by intro y; simp [torusProfile_flat,lowerLapse])
  refine ⟨b.lo,b.hi,Δ*ε^2,hw,sub,rfl,rfl,CartesianEnergy.bottom_y (Δ*ε^2),
    CartesianEnergy.top_y (Δ*ε^2),flat,?_⟩
  intro z p hp
  exact (run z P le_rfl (ε⁻¹ • p) (torus_profile_slope_bound he hp) J (Or.inl rfl)
    (fun y => History.speed (ε*P) p (offset z y)) (torus_sheet_clock_of_slope z P p he)).2

theorem open_pencil_from_disks :
    ∃ ρₐ > (0:ℝ), StrictTraceBall ρₐ ∧
    ∀ (i : Family) (κ H P : ℝ), Radius i κ H → 0 ≤ P → ∀ {K W : Set Q} {D V ρ d : ℝ},
    NormalRows.Region (symbols (fixedSelection i).e) K W → (∀ z ∈ K, z.1 ∈ Ω) →
    0 ≤ D → ∀ hV : 0 ≤ V, 0 < ρ → 0 < d →
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ B₀ : ℝ, ∀ hB : V ≤ B₀,
    ∀ (δ G₀ L₁ H₁ Λ K₀ : ℝ), 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ ∃ hΔ : 0 < Δ, 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) Λ ν₀ Δ ∧
    ∀ (E Y A D₁ C : ℝ), 0 < E → 0 ≤ Y → 0 ≤ A → 0 ≤ D₁ →
    ∃ E₀ J : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hw : 0 < Δ*ε^2,
    ∃ cut, LowerMatrix.Profile cut (Δ*ε^2) ∧
    ∀ {ξ : PressureEnergy.Space → State}
      (u : Development (MHD.CartesianEnergy.perturbedProblem ε ξ))
      (B : Box) (q : Chart) (v r₁ r₂ l₀ r₀ η : ℝ),
      Greatest u → 0 < B.start → B.start < v →
      v ∈ physicalPrefixes (MHD.CartesianEnergy.perturbedProblem ε ξ) B q →
      q.u = MHDFourCusp.Terminal.EntranceCell.physical u → q.e = branch i ε →
      ReadyFace i B q d ε K₀ → PressureTrace i B q ε r₁ r₂ →
      (∀ z ∈ Icc B.lo B.hi, (timingData i).curvature/2 ≤ Hierarchy.curvature q (event B.start z)) →
      (∀ z ∈ Icc B.lo B.hi, dist (q.args (event B.start z)) (MHD.rest,0) ≤ C*ε) →
      η ≤ ρₐ →
      let b := entryBox hw (le_refl 0)
      (∀ z : Cell b, ∀ w, (z.val 0 = b.lo 0 ∧ w = l₀) ∨ (z.val 0 = b.hi 0 ∧ w = r₀) →
        |q.Φ (event B.start z)-w| ≤ D₁*ε^26 ∧
        Interior u q.u B.start (ε^8/4) (6*ε^50) ε A (2*N+1) (foot q B.start z) ∧
        ∀ p, B.start ≤ time 2 p → time 2 p-B.start ≤ 6*ε^50 →
          ‖spaceProj 2 p-foot q B.start z‖ ≤ ε^8/4 → q.u p ∈ Metric.ball MHD.rest η) →
      (∀ z₀ : Angles, ∀ d₀ ≤ P, ∀ w : FullCover.Slope, ‖w‖ ≤ d₀ →
        let ψ := torusProfile z₀ d₀ w
        let g := lowerLapse ψ ε
        ∀ (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (hg : Lapse B g) (c : ℝ) (φ : Point → ℝ),
          let A := atlas q u.dom u.sol c sub hg
          let T := sSup (A.times (2*ε^50))
          let k := canonicalCut (position q φ) B (Cartesian.time 2) ψ cut N ν₀ ε
          ∀ hT : 0 < T, T ≤ 2*ε^50 → MatchesFace B q B k.q →
            (∀ z ∈ Icc B.lo B.hi, φ =ᶠ[𝓝 (event B.start z)] q.Φ) →
            (∀ s ∈ Ico 0 T, A.Runs φ s) → k.PrefixInputs B hw hT K ε r D V ρ B₀ E Y) →
      OpenPencil u q B.start i ε P (entranceBudget i d Δ E₀ B₀ K₀ hΔ (hV.trans hB))
        (entranceBudget i d Δ E₀ B₀ J hΔ (hV.trans hB)) B.lo B.hi := by
  obtain ⟨ρₐ,hρₐ,safe,attach⟩ := ordered_pencil_from_disks
  refine ⟨ρₐ,hρₐ,safe,?_⟩
  intro i κ H P spec hP K W D V ρ d reg hΩ hD hV hρ hd
  obtain ⟨r,hr,n,hn,price⟩ := attach i κ H P spec hP reg hΩ hD hV hρ hd
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,window⟩ :=
    price N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro E Y A D₁ C hE hY hA hD₁
  obtain ⟨E₀,J,common⟩ := window E Y A D₁ C hE hY hA hD₁
  refine ⟨E₀,J,?_⟩
  filter_upwards [common] with ε result
  obtain ⟨hw,cut,profile,solve⟩ := result
  refine ⟨hw,cut,profile,?_⟩
  intro ξ u B q v r₁ r₂ l₀ r₀ η hu ht₀ hv hp hphys heq ready trace curve start hη b ends supply
  exact (solve u B q v r₁ r₂ l₀ r₀ η hu ht₀ hv hp hphys heq ready trace curve start hη
    ends supply).forget

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.ordered_pencil_from_disks
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.open_pencil_from_disks

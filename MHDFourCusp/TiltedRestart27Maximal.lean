import MHDFourCusp.TiltedRestart27Bridge
import MHDFourCusp.TiltedJointMaximalCusp
import MHDFourCusp.TiltedJointEntryProfiles

/-!
# Eliminating the continuation callback for the torus clocks

The clocks, their centers, the angular slopes, and the actual solution
are quantified after the common entrance threshold and the cut profile.
The given regular prefix is used for its already proved time derivative
bound at the two endpoints and for smoothness of the pulled chart.
There is no request for another solution, a lifespan estimate, a larger
cell of labels, or a pressure inverse outside the old cell.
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
open PressureRows (Chart)
open PressureEnergy (Box event)
open GraphVector (StrictTraceBall)
open GraphVector.FixedWall (restart_threshold)
open Fiber (torusProfile torusPencil torusPencil_mem torusPencil_invariant)
open Collar (Interior foot)
open MHDFourCusp.Terminal (fixedSelection)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace PressureTrace Radius branch physical)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace physicalPrefixes)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (Lapse atlas position)
open Linearized (timingData)
open scoped ContDiff

/-- Both boundary labels have zero weight for the same cutoff used by
the trial energy, so their time letter is one of the paid collar words. -/
theorem PrefixInputs.endpoint_letter {k : Cut} {B : Box} {w T : ℝ}
    {hw : 0 < w} {hT : 0 < T} {K : Set Q} {ε r D V ρ B₀ E Y : ℝ}
    (raw : k.PrefixInputs B hw hT K ε r D V ρ B₀ E Y) (hN : 1 ≤ k.N) :
    let b := entryBox hw (le_refl 0)
    ∀ s ∈ Ico 0 T, ∀ z : Cell b, z.val 0 = b.lo 0 ∨ z.val 0 = b.hi 0 →
      ‖jet [none] (k.q.Φ ∘ k.F) (event s z)‖ ≤ Y := by
  intro b s hs z hz
  let b' := entryBox hw hs.1
  have low : b'.weight z.val < 1 := by
    have wall : z.val 0 = b'.lo 0 ∨ z.val 0 = b'.hi 0 := hz
    rcases wall with left|right
    · rw [Box.weight,left,b'.left]
      norm_num
    · rw [Box.weight,right,b'.right]
      norm_num
  exact ((raw.regular s hs).2 s (right_mem_Icc.mpr hs.1) z z.property
    (Or.inl low) [none] (by decide) hN).2

theorem maximal_cusp_from_disks :
    ∃ ρₐ > (0:ℝ), StrictTraceBall ρₐ ∧
    ∀ (i : Family) (κ H P : ℝ), Radius i κ H → ∀ {K W : Set Q} {D V ρ d : ℝ},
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
      ∀ z₀ : Angles, ∀ d₀ ≤ P, ∀ w : FullCover.Slope, ‖w‖ ≤ d₀ →
      let ψ := torusProfile z₀ d₀ w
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
          (k.PrefixInputs B hw hT K ε r D V ρ B₀ E Y →
           (∀ J₀ : ℝ, J₀ = J ∨ (ψ = 0 ∧ J₀ = K₀) →
             ∀ α : Cell b → ℝ, (∀ y : Cell b, k.g (event 0 y) = α y) →
             ∃ t : Fiber.Trial u q B.start i ε α
                 (Fiber.entranceBudget i d Δ E₀ B₀ J₀ hΔ (hV.trans hB)),
               t.q = k.q ∧ t.F = k.F ∧ t.T = T ∧ t.N = k.N ∧ t.S = A.times (2*ε^50)) ∧
           ∃ G : Cell b → ℝ, LastSpacing i ε 0 T (cutLevel b (k.q.J ∘ k.F)) m G ∧
             Fiber.Dynamics u k.q k.F T G i ε (B₀+1)) := by
  obtain ⟨ρₐ,hρₐ,safe,restart⟩ := restart_threshold
  refine ⟨ρₐ,hρₐ,safe,?_⟩
  intro i κ H P spec K W D V ρ d reg hΩ hD hV hρ hd
  obtain ⟨r,hr,n,hn,price⟩ :=
    maximal_cusp_family i (fixedSelection i).e (torusPencil P) reg hΩ hD hV hρ hd
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,window⟩ :=
    price N hN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro E Y A D₁ C hE hY hA hD₁
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ε*P < 1/12 :=
    (show ContinuousAt (fun x : ℝ => x*P) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  obtain ⟨E₀,J,common⟩ := window E Y hE hY
  refine ⟨E₀,J,?_⟩
  filter_upwards [common,restart i κ H spec A D₁ Y C hA hD₁ hY,
    self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with ε result patch he hP
  change 0 < ε at he
  obtain ⟨hw,cut,profile,solve⟩ := result
  refine ⟨hw,cut,profile,?_⟩
  intro ξ u B q v r₁ r₂ l₀ r₀ η hu ht₀ hv hp hphys heq ready trace curve start hη b
    ends z₀ d₀ h₀ w hw' ψ g make
  have mem : (torusPencil P).Mem ψ := torusPencil_mem z₀ h₀ hw'
  obtain ⟨ht,hnormal,hper⟩ := torusPencil_invariant P mem
  obtain ⟨sub,hg,c,φ,hT,cap,matched,hφ,runs,finish⟩ :=
    solve ψ mem ht hnormal hper u B q v r₁ r₂ hu ht₀ hv hp heq ready trace curve
  refine ⟨sub,hg,c,φ,?_⟩
  intro atlas' T k m
  refine ⟨hT,cap,matched,hφ,runs,?_⟩
  intro raw
  apply finish raw
  intro _ j hj floor mass drift
  have width : b.lo 0 < b.hi 0 := by
    change -(Δ*ε^2) < Δ*ε^2
    linarith only [hw]
  have lo (j : Fin 2) : B.lo j.succ = 0 := by rw [ready.left,CartesianEnergy.bottom_y]
  have hi (j : Fin 2) : B.hi j.succ = 2*Real.pi := by rw [ready.right,CartesianEnergy.top_y]
  have order : 16 ≤ k.N := by change 16 ≤ N; omega
  have near (s : ℝ) (hs : s ∈ Ico 0 T) (z : Cell b) :
      ∀ᶠ x in 𝓝 (event s z), Smooth k.q (k.F x) :=
    (raw.regular s hs).1 s (right_mem_Icc.mpr hs.1) z z.property
  obtain ⟨τ,hτ,progress⟩ :=
    patch u hu q φ k B b sub hg c l₀ r₀ η j T z₀ d₀ w ht₀ hT cap hη hj order width
      (CartesianEnergy.bottom_y (Δ*ε^2)) (CartesianEnergy.top_y (Δ*ε^2)) lo hi hphys heq rfl rfl rfl rfl
      ((mul_le_mul_of_nonneg_left h₀ he.le).trans hP.le) hw' start matched runs floor near
      (raw.endpoint_letter (by omega)) mass drift ends
  exact ⟨τ,hτ,eventually_of_mem (Ico_mem_nhdsLT hT) progress⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.PrefixInputs.endpoint_letter
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.maximal_cusp_from_disks

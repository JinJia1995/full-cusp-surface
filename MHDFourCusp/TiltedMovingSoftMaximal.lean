import MHDFourCusp.TiltedMovingSoftLast
import MHDFourCusp.TiltedJointMaximalCusp

/-!
# Maximal atlas with high derivatives controlled up to the open endpoint
-/
set_option autoImplicit false
set_option maxHeartbeats 14500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open FullBoundary (Problem Development Greatest)
open PressureRows (Axis Eigen Chart db dy)
open PressureEnergy (Box event)
open Divergence (dt)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace PressureTrace incoming_curvature_margin)
open MHDFourCusp.Terminal (lower lower_pos)
open MHDFourCusp.Terminal.EntranceCell.Compression
  (ReadyFace physicalPrefixes restrictFace narrow_incoming)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted
  (Lapse atlas position maximal_of_physical progress_of_patches)
open Linearized (timingData)
open scoped ContDiff

/-- Cost of every physical word along one tilted clock. The duration
test is automatic on the histories used in the centered limit. -/
def HighField (a b : Strip.Point 2) (q : Chart) (F : Point → Point) (ε T : ℝ)
    (n : ℕ) (H : ℝ) : Prop :=
  ε^50/16 ≤ T → ∀ s ∈ Ico 0 T, ∀ z : Icc a b, ∀ β : Word, β.length+3 ≤ n →
    ‖jet β (state q ∘ F) (event s z)‖ ≤ H

theorem maximal_high_family (i : Family) (e : Eigen) {K W : Set Q}
    (Ξ : ClockProfiles) {D V ρ d : ℝ}
    (reg : NormalRows.Region (symbols e) K W) (hΩ : ∀ z ∈ K, z.1 ∈ Ω)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hρ : 0 < ρ) (hd : 0 < d) :
    ∃ r > (0:ℝ), ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ m₀ : ℕ, 23 ≤ m₀ → m₀ ≤ N →
    Higher.level N m₀*m₀ ≤ 1/10 → ∀ B₀ : ℝ, ∀ hB : V ≤ B₀,
    ∀ (δ G₀ L₁ H₁ Λ K₀ : ℝ), 0 < δ → 1 ≤ L₁ → 1 ≤ H₁ →
    ∃ ν₀ Δ : ℝ, 0 < ν₀ ∧ ∃ hΔ : 0 < Δ, 2*ν₀*Δ ≤ δ ∧
    LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) Λ ν₀ Δ ∧
    ∀ (E Y : ℝ), 0 < E → 0 ≤ Y →
    ∃ E₀ J : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hw : 0 < Δ*ε^2,
    ∃ cut, LowerMatrix.Profile cut (Δ*ε^2) ∧ ∃ H₀ ≥ (0:ℝ),
    ∀ ψ, Ξ.Mem ψ →
    (∀ y (s : ℝ), ψ (y + s • dt) = ψ y) →
    (∀ y (s : ℝ), ψ (y + s • db) = ψ y) →
    (∀ j : Axis, Function.Periodic ψ ((2*Real.pi) • dy j)) →
    ∀ {P : Problem 2 State} (u : Development P) (B : Box) (q : Chart) (v r₁ r₂ : ℝ),
      Greatest u → 0 < B.start → B.start < v → v ∈ physicalPrefixes P B q →
      q.e = e.scaled ε → ReadyFace i B q d ε K₀ → PressureTrace i B q ε r₁ r₂ →
      (∀ z ∈ Icc B.lo B.hi, (timingData i).curvature/2 ≤ Hierarchy.curvature q (event B.start z)) →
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
          (k.PrefixInputs B hw hT K ε r D V ρ B₀ E Y →
           (T ≤ (51/49)*ε^50 → ∀ j > (0:ℝ), (∀ s ∈ Ico 0 T, j ≤ m s) →
             k.RestartMass b ε T →
             (∀ s ∈ Ico 0 T, ∀ z : Cell b, k.q.J (k.F (event s z)) ≤ 1 ∧
               ‖state k.q (k.F (event s z)) - state k.q (event B.start z)‖ ≤ ε^5) →
             ∃ τ > (0:ℝ), ∀ᶠ s in 𝓝[<] T, A.Patch φ s (s+τ)) →
           (∀ J₀ : ℝ, J₀ = J ∨ (ψ = 0 ∧ J₀ = K₀) →
             ∀ α : Cell b → ℝ, (∀ y : Cell b, k.g (event 0 y) = α y) →
             ∃ t : Fiber.Trial u q B.start i ε α
                 (Fiber.entranceBudget i d Δ E₀ B₀ J₀ hΔ (hV.trans hB)),
               t.q = k.q ∧ t.F = k.F ∧ t.T = T ∧ t.N = k.N ∧ t.S = A.times (2*ε^50)) ∧
           HighField b.lo b.hi k.q k.F ε T m₀ H₀ ∧
           ∃ G : Cell b → ℝ, LastSpacing i ε 0 T (cutLevel b (k.q.J ∘ k.F)) m G ∧
             Fiber.Dynamics u k.q k.F T G i ε (B₀+1)) := by
  obtain ⟨M,L,hTest⟩ := StripNorm.uniform_test (S := Top.form) reg
    (fun z hz => ((metric_smooth (hΩ z hz)).comp z contDiffAt_fst).continuousAt.continuousWithinAt)
    (fun z hz => metric_pos (hΩ z hz)) (fun z _ => metric_comm z.1)
  have ht : Cartesian.time 2 dt = 1 := by simp [Cartesian.time,dt,Cartesian.e]
  have hb : Cartesian.time 2 db = 0 := by
    change Cartesian.time 2 (Cartesian.e (some 0)) = 0
    simp [Cartesian.time,Cartesian.e]
  have hy (j : Axis) : Cartesian.time 2 (dy j) = 0 := by
    change Cartesian.time 2 (Cartesian.e (some j.succ)) = 0
    simp [Cartesian.time,Cartesian.e]
  obtain ⟨r,hr,n,hn,price⟩ := canonical_high_family i e (Cartesian.time 2) Ξ reg hΩ
    ht hb hy hD hV hρ hd
  refine ⟨r,hr,n,hn,?_⟩
  intro N hN m₀ hm₀ hmN smallN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  obtain ⟨ν₀,Δ,hν,hΔ,hsize,plan,threshold⟩ :=
    price N hN m₀ hm₀ hmN smallN B₀ hB δ G₀ L₁ H₁ Λ K₀ hδ hL hH
  refine ⟨ν₀,Δ,hν,hΔ,hsize,plan,?_⟩
  intro E Y hE hY
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, (51/50)*i.k*ε^47 + 3*ε < lower i*Δ^2 :=
    (show ContinuousAt (fun x : ℝ => (51/50)*i.k*x^47 + 3*x) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using mul_pos (lower_pos i) (pow_pos hΔ 2))
  obtain ⟨E₀,J,all⟩ := threshold M L E Y hE hY hTest
  refine ⟨E₀,J,?_⟩
  filter_upwards [all,aperture_margin i hΔ hd,incoming_curvature_margin,
    lapse_family Ξ d,narrow_incoming i hΔ hd,
    fee.filter_mono nhdsWithin_le_nhds] with ε res small bend lapse narrow price'
  obtain ⟨hw,cut,hcut,H₀,hH₀,solve⟩ := res
  obtain ⟨he,width,margin⟩ := small
  refine ⟨hw,cut,hcut,H₀,hH₀,?_⟩
  intro ψ mem htime hnormal hper P u B q v r₁ r₂ greatest hstart hv hp heq ready tr curve b g make
  have hψ := mem.smooth
  have sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi := by
    rw [ready.left,ready.right]
    exact CartesianEnergy.cells width
  have hg : Lapse B g := lapse ψ mem htime hper B ready.left ready.right
  obtain ⟨c,_,_,bound,upper,φ,matched,entryGerm,hu,hφ,runs⟩ :=
    maximal_of_physical greatest hstart hv hp (show 0 < 2*ε^50 by positivity) sub hg
  refine ⟨sub,hg,c,φ,?_⟩
  intro A T k m
  have hT : 0 < T := bound.1
  refine ⟨hT,bound.2,matched,entryGerm,runs,?_⟩
  intro raw restart
  have per (j : Axis) : B.shift j = (2*Real.pi) • dy j := by
    rw [Box.shift,ready.right,ready.left,CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
    rfl
  have step (short : T ≤ (51/49)*ε^50) (j : ℝ) (hj : 0 < j)
      (floor : ∀ s ∈ Ico 0 T, j ≤ m s) (mass : k.RestartMass b ε T)
      (control : ∀ s ∈ Ico 0 T, ∀ z : Cell b, k.q.J (k.F (event s z)) ≤ 1 ∧
        ‖state k.q (k.F (event s z)) - state k.q (event B.start z)‖ ≤ ε^5) :
      ∃ v ∈ A.times (2*ε^50), T < v :=
    progress_of_patches he hT runs short j hj floor
      (fun l hl f => restart short l hl f mass control)
  have data (s) (hs : s ∈ Ico 0 T) :
      let b' := entryBox hw hs.1
      b'.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)) ∧
      k.CollarJets b' Y ∧ (k.EntryBend b' ε ∨ k.WallSigns b' ∨ k.ExteriorJets b' ε ρ (V+1)) := by
    obtain ⟨chart,collar⟩ := raw.regular s hs
    refine ⟨chart,collar,?_⟩
    rcases raw.boundary with osc | other
    · left
      obtain ⟨_,restrict⟩ := narrow
      obtain ⟨_,_,face,trace⟩ := restrict B k.q r₁ r₂ K₀ (ready.transfer matched) (tr.transfer matched)
      obtain ⟨G,_,hG⟩ := entry_profile_bound d hψ
      have fixed := fun x => LowerMaterial.invariant_derivative ψ x dt
        (hψ.differentiable (by simp) x) (htime x)
      have entry : k.EntryData (entryBox hw hs.1) (restrictFace B hw) i ψ (Δ*ε^2) ε K₀ G :=
        EntryData.of_ready hw hs.1 face ht hb hy rfl rfl hψ fixed (hG _ width) chart
      exact entry.entryBend he price' hb hnormal trace
        (fun z => (bend i).trans_le (matched.curvature curve z (sub z.property))) osc
    · exact Or.inr (other s hs)
  obtain ⟨paid,control,rates,initialLow,higher,atEnd⟩ :=
    solve ψ mem htime hnormal hper B k.q T hT r₁ r₂ (A.times (2*ε^50)) heq (ready.transfer matched) (tr.transfer matched)
      (fun j => by rw [← per j]; exact hφ j) (fun j => by rw [← per j]; exact hu j)
      raw.incoming data raw.region raw.two raw.initial raw.energy
  have endpt : k.CanonicalLast (entryBox hw hT.le) i ε T B₀ K := atEnd upper step
  refine ⟨?_,?_⟩
  · intro J₀ hJ
    exact CanonicalLast.trial (u := u) (q := q) (φ := φ) (B := B) (i := i)
      (c := c) (sub := sub) (hg := hg) (hw := hw) (hT := hT) (E := E₀) (J₀ := J₀)
      endpt hΔ (hV.trans hB) (by change 16 ≤ N; omega) width reg heq rfl rfl rfl hstart
      (ready.transfer matched) (tr.transfer matched)
      (fun z hz => (bend i).trans_le (matched.curvature curve z hz))
      runs upper initialLow (fun z => (control 0 ⟨le_rfl,hT⟩ z).1)
      (rates J₀ hJ) raw.region raw.initial paid
      (fun short j hj floor mass => step short j hj floor mass control)
  obtain ⟨G,last,hc⟩ := endpt.physical hT he hΔ hw width margin reg heq hg.cont ht hb hy
    (B := B) rfl (ready.transfer matched) (tr.transfer matched)
    (fun z hz => (bend i).trans_le (matched.curvature curve z hz))
  have cusp : Fiber.CauchyCusp u k.q k.F T G :=
    Fiber.PhysicalCusp.of_runs (q := q) (φ := φ) (u := u) (sub := sub)
    (hg := hg) (c := c) hc hstart hT ht hb hy runs
  obtain ⟨v',cv,lv,err,_⟩ := endpt.trace [none] (by simp)
  have hb₀ := hV.trans hB
  have bound₀ : HighField b.lo b.hi k.q k.F ε T m₀ H₀ := by
    intro late
    obtain ⟨z,_,wall⟩ := last.contact
    have hs := (wall 0 ⟨le_rfl,hT⟩).1
    rw [sub_zero] at hs
    exact higher ((mul_le_mul_of_nonneg_left late (mul_pos (clockFactor_pos i) he).le).trans hs)
  exact ⟨bound₀,G,last,cusp.enrich hT he (by positivity) last reg heq
    (fun s hs y => ⟨(endpt.germs s hs y).smooth,endpt.center s hs y⟩)
    (fun s hs y => (endpt.near s hs y).self_of_nhds) ⟨v',cv,lv,err⟩⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.maximal_high_family

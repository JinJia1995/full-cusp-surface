import MHDFourCusp.TiltedMovingTerminal

/-!
# The moving minimizer approaches the supported physical point

Recover the terminal spacing of the selected chart from uniqueness
of its left limit. In particular the moving minimizer, the normal
profile, and the pole all refer to the given terminal contact,
including at period seams.
-/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8100
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (et)
open PressureRows (Chart db)
open Divergence (dt)
open CartesianEnergy (perturbedProblem)
open Roof (follow)
open Sobolev (poleMatrix)
open scoped ContDiff

variable {ε k : ℝ}

def movingRay {a b : Strip.Point 2} (q : Chart) (F : Point → Point)
    (y : Icc a b) (M : ℝ → ℝ) (s : ℝ) :=
  physicalRay q F (normalLabel y (M s)) s

private theorem moving_coordinates {a b : Strip.Point 2} {q : Chart} {F : Point → Point}
    {y : Icc a b} {M : ℝ → ℝ} {t₀ T : ℝ} {Y : Point} (hT : 0 < T)
    (stamp : ∀ s ∈ Ico 0 T, F (atLabel s (normalLabel y (M s))) =
      atLabel (t₀+s) (normalLabel y (M s)))
    (fixed : ∀ s, F (atLabel s y) = atLabel (t₀+s) y)
    (anchor : Tendsto (physicalRay q F y) (𝓝[<] T) (𝓝 Y))
    (pos : Tendsto (fun s => normalPosition q F y s (M s)) (𝓝[<] T) (𝓝 (PressureRows.label Y))) :
    Tendsto (movingRay q F y M) (𝓝[<] T) (𝓝 Y) := by
  apply tendsto_pi_nhds.mpr
  intro j
  cases j with
  | none =>
    refine (tendsto_pi_nhds.mp anchor none).congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with s hs
    unfold movingRay physicalRay Chart.graph
    rw [stamp s hs,fixed]
    simp [atLabel,db,Divergence.dx,dt,Cartesian.e]
  | some j =>
    cases j using Fin.cases with
    | zero =>
      refine pos.congr' ?_
      filter_upwards with s
      change normalPosition q F y s (M s) = PressureRows.label (q.graph _)
      rw [Chart.graph_label]
      rfl
    | succ j =>
      refine (tendsto_pi_nhds.mp anchor (some j.succ)).congr' ?_
      filter_upwards [Ico_mem_nhdsLT hT] with s hs
      unfold movingRay physicalRay Chart.graph
      rw [stamp s hs,fixed]
      simp [atLabel,db,Divergence.dx,dt,Cartesian.e,Pi.single_apply]

theorem Budget.moving_curve (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      Source u q₀ t₀ ε c k A a b →
      ∀ z, let d := h.trial z
           let y := h.center z
           let H := (h.sheet z).G
           ∃ (W : Icc a b → ℝ) (Z : Icc a b → Q) (R : Icc a b → State)
              (D : Icc a b → ℝ) (v : Icc a b → Q) (M : ℝ → ℝ),
           DomainTrace u d.q d.F d.T H W Z R D ∧
           Differential u d.q d.F d.T H i ε (w.B₀+1) Z v ∧
           Z y = follow T h.label h.field z ∧
           Tendsto M (𝓝[<] d.T) (𝓝 (h.label z)) ∧
           (∀ s ∈ Ico 0 d.T,
             Tube.Minimizes (normalSpacing d.q d.F y s) r (M s) ∧
             movingRay d.q d.F y M s ∈ u.dom ∧
             Cartesian.time 2 (movingRay d.q d.F y M s) = t₀+s) ∧
           (∀ᶠ s in 𝓝[<] d.T, |M s| ≤ r/2 ∧ ∀ x,
             Tube.Minimizes (normalSpacing d.q d.F y s) r x → x = M s) ∧
           Tendsto (movingRay d.q d.F y M) (𝓝[<] d.T) (𝓝 (Y z)) ∧
           Tendsto (u.sol ∘ movingRay d.q d.F y M) (𝓝[<] d.T) (𝓝 (Z y).1) ∧
           Tendsto (fun s => normalSpacing d.q d.F y s (M s)/(d.T-s))
             (𝓝[<] d.T) (𝓝 (-(v y).2.1.1)) ∧
           Tendsto (fun s => (t₀+T z - Cartesian.time 2 (movingRay d.q d.F y M s)) •
             fderiv ℝ u.sol (movingRay d.q d.F y M s)) (𝓝[<] d.T)
             (𝓝 (poleMatrix d.q (Z y) (v y))) := by
  filter_upwards [w.moving i hk] with ε moving
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right src z d y H
  obtain ⟨G,m,W,Z,R,D,v,last,tr,_,diff,move⟩ := moving d hr left right src
  have past := (h.sheet z).last
  rw [h.time,h.chart,h.map] at past
  have eq : G = (h.sheet z).G := funext fun y =>
    tendsto_nhds_unique (last.limit.tendsto_at y) (past.limit.tendsto_at y)
  subst G
  have unit := center_speed (p := h.p z) (κ := κ) (h.phase z)
  obtain ⟨M,lim,run,unique,rate,place,stateLimit,grad⟩ := move y (h.zero z) unit
  have step (s : ℝ) (hs : s ∈ Ico 0 d.T) := (run s hs).2.2 _ (run s hs).2.1.1
  obtain ⟨lon,read,_⟩ := h.terminal_matches started z (h.phase z) tr
  have x : W y = PressureRows.label (Y z) := lon.symm.trans (h.terminal_position started z)
  rw [x] at place
  have anchor := h.anchor z
  rw [h.chart,h.map,h.time] at anchor
  have fixed (s) : d.F (atLabel s y) = atLabel (t₀+s) y := by
    rw [d.clock,unit y (fun _ => rfl),mul_one]
  refine ⟨W,Z,R,D,v,M,tr,diff,read.symm,lim,?_,unique,?_,stateLimit,rate,?_⟩
  · intro s hs
    refine ⟨(run s hs).2.1,(step s hs).2.1,?_⟩
    unfold movingRay physicalRay Chart.graph
    rw [(step s hs).1]
    simp [atLabel,Cartesian.time,db,Divergence.dx,dt,Cartesian.e]
  · exact moving_coordinates d.pos (fun s hs => (step s hs).1) fixed anchor place
  · rw [← h.stop z,h.time z]
    exact grad

#print axioms Budget.moving_curve
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

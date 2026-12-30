import MHDFourCusp.TiltedJointMaximalCusp
import MHDFourCusp.TiltedChartSheet

/-!
# The maximal pressure history as a sheet in the same development

The initial graph equality comes from the zero stage of the atlas.
All the other fields are the original maximal-history data; in particular
the bound on the limiting time jet is not replaced by a new constant.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set
open FullBoundary (Problem Development)
open PressureEnergy (Box event)
open PressureRows (Chart)
open Divergence (dt)
open FullCover (Angles Slope)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted
  (atlas Lapse position sectionPoint sectionPoint_eq)

variable {P : Problem 2 State} {u : Development P} {q : Chart} {b B : Box}
  {g φ : Point → ℝ} {c T ε B₀ : ℝ} {i : Family} {m : ℝ → ℝ} {G α : Cell b → ℝ}
  {sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi} {hg : Lapse B g}

/-- A direct constructor, so `T`, `B`, `G` and the clock map reduce by definition. -/
def runs_to_sheet (hT : 0 < T)
    (runs : ∀ s ∈ Ico 0 T, (atlas q u.dom u.sol c sub hg).Runs φ s)
    (clock : ∀ y : Cell b, g (event 0 y) = α y)
    (last : LastSpacing i ε 0 T
      (cutLevel b ((position q φ).J ∘ affineClock (Cartesian.time 2) (B.start • dt) g)) m G)
    (dyn : Dynamics u (position q φ) (affineClock (Cartesian.time 2) (B.start • dt) g)
      T G i ε (B₀+1)) : Sheet u q B.start i ε α where
  q := position q φ
  F := affineClock (Cartesian.time 2) (B.start • dt) g
  T := T
  pos := hT
  m := m
  G := G
  B := B₀+1
  row := rfl
  initial := by
    intro y
    have h : φ (sectionPoint B g 0 y) = q.Φ (event B.start y) :=
      (runs 0 ⟨le_rfl,hT⟩).initial y
    rw [sectionPoint,zero_mul,add_zero] at h
    exact h
  clock := by
    intro s y
    change affineClock (Cartesian.time 2) (B.start • dt) g (event s y) =
      event (B.start+s*α y) y
    rw [← sectionPoint_eq hg,sectionPoint,clock y]
  last := last
  dynamics := dyn

/-- Apply to the final existential of `Cut.maximal_cusp`, after supplying
its regular-prefix and local-restart estimates. No new existence or
compatibility assumption on the terminal slice is needed. -/
theorem maximal_sheet (hT : 0 < T)
    (runs : ∀ s ∈ Ico 0 T, (atlas q u.dom u.sol c sub hg).Runs φ s)
    (clock : ∀ y : Cell b, g (event 0 y) = α y)
    (terminal : ∃ G : Cell b → ℝ, LastSpacing i ε 0 T
        (cutLevel b ((position q φ).J ∘ affineClock (Cartesian.time 2) (B.start • dt) g)) m G ∧
      Dynamics u (position q φ) (affineClock (Cartesian.time 2) (B.start • dt) g) T G i ε (B₀+1)) :
    ∃ h : Sheet u q B.start i ε α, h.T = T ∧ h.B = B₀+1 ∧ h.q = position q φ ∧
      h.F = affineClock (Cartesian.time 2) (B.start • dt) g ∧ h.m = m := by
  obtain ⟨G,last,dyn⟩ := terminal
  exact ⟨runs_to_sheet hT runs clock last dyn,rfl,rfl,rfl,rfl,rfl⟩

theorem flat_sheet_clock (ε : ℝ) (y : Cell b) :
    lowerLapse (fun _ => 0) ε (event 0 y) = 1 := by
  simp [lowerLapse]

theorem torus_sheet_clock (y₀ : Angles) (d : ℝ) (w : Slope) (ε : ℝ) (y : Cell b) :
    lowerLapse (torusProfile y₀ d w) ε (event 0 y) =
      History.speed (ε*d) (ε • w) (offset y₀ y) :=
  torusProfile_rate y₀ d w ε 0 y

/-- A clock of physical slope `p` uses a bounded, normalized slope in the profile. -/
theorem torus_sheet_clock_of_slope (y₀ : Angles) (d : ℝ) (p : Slope) (he : 0 < ε) (y : Cell b) :
    lowerLapse (torusProfile y₀ d (ε⁻¹ • p)) ε (event 0 y) =
      History.speed (ε*d) p (offset y₀ y) := by
  rw [torus_sheet_clock,smul_inv_smul₀ he.ne']

theorem torus_profile_slope_bound {d : ℝ} {p : Slope} (he : 0 < ε) (hp : ‖p‖ ≤ ε*d) :
    ‖ε⁻¹ • p‖ ≤ d := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
  exact (inv_mul_le_iff₀ he).mpr hp

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

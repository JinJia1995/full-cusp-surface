import MHDFourCusp.TiltedContactTimes
import MHDFourCusp.TiltedMovingUniform
import MHDFourCusp.TiltedMovingSupport

/-!
# Lifting the left trace to every physical column

The solution is only known to be periodic on the development. Extending
its *values* by zero for the purpose of applying the periodicity lemma
also transports the physical trace to the specified torus representative.
Membership at arbitrarily late times on a column gives the entire
earlier column by the segment property of that very same development.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Topology Set
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Axis Chart label)

variable {P : Problem 2 State} {u : Development P} {t s x : ℝ} {y z : Angles}

theorem sol_at_angle (per : ∀ j, P.period j = 2*Real.pi)
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = y j-z j)
    (mem : event t x y ∈ u.dom) :
    event t x z ∈ u.dom ∧ u.sol (event t x y) = u.sol (event t x z) := by
  have phase' : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = event t x y (some j.succ)-z j := by
    change ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = FullAtlas.transverse (event t x y) j-z j
    rw [FullAtlas.transverse_event]
    exact phase
  have eq := angle_transfer (fun p => p ∈ u.dom)
    (fun j => by rw [← per j]; exact fun p => propext (u.periodic j p)) phase'
  rw [FullAtlas.time_event,FullAtlas.long_event] at eq
  have new : event t x z ∈ u.dom := Eq.mp eq mem
  have periodic (j : Axis) : Function.Periodic (u.dom.indicator u.sol)
      ((2*Real.pi) • Cartesian.e (some j.succ)) := by
    rw [← per j]
    intro p
    by_cases hp : p ∈ u.dom
    · rw [indicator_of_mem ((u.periodic j p).mpr hp),indicator_of_mem hp,u.shift j p hp]
    · rw [indicator_of_not_mem (mt (u.periodic j p).mp hp),indicator_of_not_mem hp]
  have value := angle_transfer _ periodic phase'
  rw [FullAtlas.time_event,FullAtlas.long_event,indicator_of_mem mem,indicator_of_mem new] at value
  exact ⟨new,value⟩

theorem vertical_earlier (late : ∀ᶠ w in 𝓝[<] s, event w x z ∈ u.dom)
    (ht : t ∈ Ico 0 s) : event t x z ∈ u.dom := by
  have after : ∀ᶠ w in 𝓝[<] s, t < w :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.2)
  obtain ⟨w,hw,htw⟩ := (late.and after).exists
  have down := u.segment _ hw (show t ∈ Icc 0 (Cartesian.time 2 (event w x z)) by
    rw [FullAtlas.time_event]; exact ⟨ht.1,htw.le⟩)
  simpa only [FullBoundary.vertical,FullAtlas.long_event,FullAtlas.transverse_event] using down

theorem trace_at_angle (per : ∀ j, P.period j = 2*Real.pi)
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = y j-z j)
    (late : ∀ᶠ w in 𝓝[<] s, event w x y ∈ u.dom)
    {v : State} (lim : Tendsto (fun w => u.sol (event w x y)) (𝓝[<] s) (𝓝 v)) :
    (∀ t ∈ Ico 0 s, event t x z ∈ u.dom) ∧
      Tendsto (fun w => u.sol (event w x z)) (𝓝[<] s) (𝓝 v) ∧
      physicalTrace u s z x = v := by
  have mem := late.mono fun _ hw => sol_at_angle per phase hw
  have endpt : Tendsto (fun w => u.sol (event w x z)) (𝓝[<] s) (𝓝 v) :=
    lim.congr' (mem.mono fun _ hw => hw.2)
  exact ⟨fun _ ht => vertical_earlier (mem.mono fun _ hw => hw.1) ht,endpt,endpt.limUnder_eq⟩

variable {a b : Strip.Point 2} {q₀ : Chart} {w : Budget}
  {t₀ ε κ : ℝ} {i : Family} {T : Angles → ℝ} {Y : Angles → Point}

/-- The position in the quantitative inverse theorem equals the point
selected by the contact construction, at its prescribed label. -/
theorem CenteredPencil.limit_label
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y) (z : Angles)
    {X A : Icc a b → ℝ} {Z : Icc a b → Q} {R : Icc a b → State}
    (trace : DomainTrace u (h.sheet z).q (h.sheet z).F (h.sheet z).T (h.sheet z).G X Z R A) :
    label (Y z) = X (h.center z) := by
  rw [tendsto_nhds_unique (h.anchor z) (trace.graphLimit (h.center z))]
  simp only [limitPoint,map_add,map_smul,PressureRows.label_b,smul_eq_mul,mul_one]
  abel

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.trace_at_angle
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CenteredPencil.limit_label

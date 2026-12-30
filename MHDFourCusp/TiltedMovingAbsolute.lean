import MHDFourCusp.TiltedMovingPoleLaw
import MHDFourCusp.TiltedMovingAngle

/-!
# The actual incoming line in absolute physical coordinates

The rate is the negative of the physical terminal time derivative
at the chosen pressure label. The path has the prescribed transverse
coordinates for every time in its regular interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 11000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open FullSine (et ea)
open PressureRows (Chart Args db)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)
open Roof (follow)
open scoped ContDiff

variable {ε t₀ κ k : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

def spacingAt (z : Angles) (t l : ℝ) :=
  normalSpacing (h.trial z).q (h.trial z).F (h.center z) (t-t₀) l

def longitudeAt (z : Angles) (t l : ℝ) :=
  normalPosition (h.trial z).q (h.trial z).F (h.center z) (t-t₀) l

def physicalPoint (z : Angles) (t l : ℝ) := event t (h.longitudeAt z t l) z

def terminalState (z : Angles) := follow T h.label h.field z
def dStar (z : Angles) := -((follow T h.label (fderiv ℝ h.field) z et).2.1.1)
def betaStar (z : Angles) :=
  (follow T h.label (fderiv ℝ (fderiv ℝ h.field)) z ea ea).2.1.1 / 6
def FStar (z : Angles) := (follow T h.label (fderiv ℝ h.field) z ea).1

theorem physical_read (started : 0 < t₀) (z : Angles) {t l : ℝ}
    (ht : t ∈ Ico t₀ (t₀+T z)) (hl : l ∈ Icc (a 0) (b 0)) :
    let d := h.trial z
    let y := h.center z
    let p := physicalRay d.q d.F (normalLabel y l) (t-t₀)
    let q := h.physicalPoint z t l
    Cartesian.time 2 p = t ∧ Cartesian.longitudinal 2 p = h.longitudeAt z t l ∧
    q ∈ u.dom ∧ u.sol q = u.sol p ∧ fderiv ℝ u.sol q = fderiv ℝ u.sol p := by
  intro d y p q
  have hs : t-t₀ ∈ Ico 0 (T z) := ⟨sub_nonneg.mpr ht.1,by
    rw [sub_lt_iff_lt_add,add_comm]; exact ht.2⟩
  obtain ⟨_,time,lon,read⟩ := h.angle_event started z hs hl
  rw [add_sub_cancel] at time read
  exact ⟨time,lon,read⟩

end CenteredPencil

theorem Budget.match_rate (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      ∀ z, let x := pressureArgs (h.terminalState z)
           let W := angularGradient T z
           x.1 ∈ Ω → (fixedEigen i).Regular x →
           Wave.numerator i x W * (-h.dStar z) =
             Wave.amplitude ε i x * (Wave.length x.2 * Wave.derivative i x) := by
  obtain ⟨C,_,price⟩ := w.field_bounds i
  filter_upwards [w.terminal_identity i hk,price] with ε id cost
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row z x W safe reg
  let d := h.trial z
  let y := h.center z
  have pay := cost h started hr left right lo up
  have dyn := (h.sheet z).dynamics
  rw [h.chart,h.map,h.time] at dyn
  obtain ⟨X,Z,R,D,v,tr,_,diff,_⟩ := dyn
  have stamp := h.field_time started (fun p hp => (pay p hp).1)
    (fun p hp j hj => (pay p hp).2 j (hj.trans (by decide))) z diff
  have eq : pressureArgs (Z y) = x :=
    congrArg pressureArgs (h.terminal_matches started z (h.phase z) tr).2.1.symm
  have clock : -h.dStar z = (v y).2.1.1 := by
    rw [CenteredPencil.dStar,stamp,neg_neg]
  have law := id h started hr left right lo up src z tr diff
  have col : d.q.e.vector x = Wave.amplitude ε i x • Wave.physicalColumn i x := by
    rw [d.row,row]
    exact Wave.scaled_column ε i safe
  have fac : groupFactor d.q.e x W = Wave.numerator i x W := by
    rw [d.row,row]
    exact Wave.group_factor reg.speed W
  rw [eq] at law
  rw [clock,← fac,law,Wave.derivative,Wave.genuine_eq reg.speed,col]
  have pair : ((Wave.amplitude ε i x • Wave.physicalColumn i x,0) : Args) =
      Wave.amplitude ε i x • ((Wave.physicalColumn i x,0) : Args) := by
    rw [Prod.smul_mk,smul_zero]
  rw [pair,map_smul,d.row,row]
  rfl

#print axioms Budget.match_rate
#print axioms CenteredPencil.physical_read
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

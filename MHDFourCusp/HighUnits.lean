import MHDFourCusp.EntranceCellGradient
import EntryTransfer

/-!
# Centered physical and pressure coordinates at an incoming point

Fix the reference spacing j at the center. In physical coordinates
we shrink all four axes by r. In pressure coordinates we shrink time
and the transverse axes by r and the label by r/j. The second copy
of the state then has label derivative one on the reference graph
at the center, with the same fixed row for every amplitude.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Cartesian
open MHD MHD.PressureWord
open MHD.PressureRows (label db)

def radius (ε : ℝ) := ε^206
def error (n : ℕ) (ε : ℝ) := ε^(113+206*n)

def physical (z : Point) (r : ℝ) (U : Point → State) (h : Point) := U (z+r • h)

def signal (z : Point) (r j ε : ℝ) (U : Point → State) (h : Point) :=
  (j/(r*ε)) • (physical z r U h - U z)

def augmented (z : Point) (r j ε : ℝ) (U : Point → State) (h : Point) :=
  (physical z r U h,signal z r j ε U h)

def rescale (p : Point) (r j : ℝ) (h : Point) : Point :=
  p + r • h + ((r/j-r)*label h) • db

def height (p : Point) (r j : ℝ) (Φ : Point → ℝ) (h : Point) :=
  r⁻¹*(Φ (rescale p r j h)-Φ p)

variable {i : Family} {ρ L B : ℝ} (c : Sample i ρ L B)

def actual := augmented c.z (radius c.ε) (c.J c.p) c.ε c.u.sol
def plane := augmented c.z (radius c.ε) (c.J c.p) c.ε c.d.sol
def actualHeight := height c.target (radius c.ε) (c.J c.p) c.f.Φ
def planeHeight := height c.p (radius c.ε) (c.J c.p) (c.w.Φ ∘ Regional.planeProj)

end MHDFourCusp.Terminal.EntranceCell.Dilation
end

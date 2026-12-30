import MHDFourCusp.FieldStrict
import MHDFourCusp.FieldFirst

/-!
# Sharp comparison at any two transverse angles
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {V : ℝ → ℝ} {q b ε K L C u v : ℝ}

/-- The first-order approximation of the transition field.
It does not assert existence or uniqueness of an exact crossing. -/
def center (V : ℝ → ℝ) (q ε : ℝ) := b₀ + ν V q * ε

structure Pair (V : ℝ → ℝ) (q b ε K C u v : ℝ) : Prop where
  gap : |ε*(u-v) - (difference b (strength V q) + ε*sigma V q b)| ≤ K*ε^2
  fast : C*ε^2 < center V q ε-b → (center V q ε-b)/(32*strength V q*ε) < v-u
  slow : C*ε^2 < b-center V q ε → (b-center V q ε)/(32*strength V q*ε) < u-v

theorem Shape.pair (h : Shape V q) (hb : b ∈ fields) (he : 0 < ε)
    (hk : 0 < K) (hl : 0 < L) (hs : ε*L ≤ 1/4)
    (bound : |displacement V q b - ν V q| ≤ L*|b-b₀|)
    {i j : Family} (hi : i.branch = 1) (hj : j.branch = -1)
    (g : GapEstimate b (strength V q) ε K (shift b V q i) (shift b V q j) u v) :
    Pair V q b ε K (4*(16*strength V q*K+L*|ν V q|)) u v := by
  have err := recenter he hl hs bound (h.normalized hb i j hi hj g hk)
  have hm := h.amplitude
  have steps := both_sides hm he (by positivity) (coefficient_lower hb hm) err
  rw [neg_sub] at steps
  refine ⟨?_,steps.1,steps.2⟩
  have e := g.second
  rw [h.shift_fast hb hi,h.shift_slow hb hj] at e
  exact e

theorem Pair.fast_lt (p : Pair V q b ε K C u v) (hm : 0 < strength V q)
    (he : 0 < ε) (hc : 0 < C) (h : C*ε^2 < center V q ε-b) : u < v :=
  sub_pos.mp ((div_pos (lt_trans (by positivity) h) (by positivity)).trans (p.fast h))

theorem Pair.slow_lt (p : Pair V q b ε K C u v) (hm : 0 < strength V q)
    (he : 0 < ε) (hc : 0 < C) (h : C*ε^2 < b-center V q ε) : v < u :=
  sub_pos.mp ((div_pos (lt_trans (by positivity) h) (by positivity)).trans (p.slow h))

theorem Pair.coincidence (p : Pair V q b ε K C u v) (hm : 0 < strength V q)
    (he : 0 < ε) (hc : 0 < C) (eq : u = v) :
    |b-center V q ε| ≤ C*ε^2 :=
  abs_sub_le_iff.mpr
    ⟨le_of_not_gt fun h => (p.slow_lt hm he hc h).ne eq.symm,
     le_of_not_gt fun h => (p.fast_lt hm he hc h).ne eq⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.pair
#print axioms MHDFourCusp.MHD.General.SingleBump.Pair.fast_lt
#print axioms MHDFourCusp.MHD.General.SingleBump.Pair.slow_lt
#print axioms MHDFourCusp.MHD.General.SingleBump.Pair.coincidence

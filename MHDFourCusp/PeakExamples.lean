import MHDFourCusp.PeakClassify

/-!
# Offsets on the compatibility hyperplane realizing every listed order
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

open Prescribed (Rank)
open Family (leftFast leftSlow rightSlow rightFast)

variable {α : Type} [LinearOrder α] {p : Family → α} {d : Family → ℝ}
    {i j k l : Family} {r : Rank}

theorem Sequence4.preserves (h : Sequence4 p i j k l) (g : Sequence4 d i j k l)
    (all : ∀ a, a = i ∨ a = j ∨ a = k ∨ a = l) : Preserves p d := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨u,v,w⟩ := g
  intro x y lt
  rcases all x with hx|hx|hx|hx <;> rcases all y with hy|hy|hy|hy <;>
    subst x y <;> order

def place (x : ℝ) : Family → ℝ
  | .leftFast => 0
  | .leftSlow => x
  | .rightSlow => x + slow b₀
  | .rightFast => fast b₀

theorem place_balanced (x : ℝ) : Balanced (place x) := by
  simp only [Balanced,place,sub_zero,add_sub_cancel_left,div_self (fast_pos critical_mem).ne',
    div_self (slow_pos critical_mem).ne']

theorem Five.examples (h : Five p) : ∃ d, Balanced d ∧ Preserves p d := by
  have s := slow_pos critical_mem
  have f := speed_gap
  rcases h with a|a|a|a|a
  · refine ⟨_,place_balanced (-2*slow b₀),a.preserves ?_ (by decide)⟩
    simp only [Sequence4,place]; refine ⟨?_,?_,?_⟩ <;> linarith only [s,f]
  · refine ⟨_,place_balanced (-slow b₀/2),a.preserves ?_ (by decide)⟩
    simp only [Sequence4,place]; refine ⟨?_,?_,?_⟩ <;> linarith only [s,f]
  · refine ⟨_,place_balanced ((fast b₀-slow b₀)/2),a.preserves ?_ (by decide)⟩
    simp only [Sequence4,place]; refine ⟨?_,?_,?_⟩ <;> linarith only [s,f]
  · refine ⟨_,place_balanced (fast b₀-slow b₀/2),a.preserves ?_ (by decide)⟩
    simp only [Sequence4,place]; refine ⟨?_,?_,?_⟩ <;> linarith only [s,f]
  refine ⟨_,place_balanced (fast b₀+slow b₀),a.preserves ?_ (by decide)⟩
  simp only [Sequence4,place]; refine ⟨?_,?_,?_⟩ <;> linarith only [s,f]

theorem Ten.examples (h : Ten r) : ∃ d, Balanced d ∧ Preserves r d := by
  rcases h with a|a
  · exact a.examples
  obtain ⟨d,g,e⟩ := a.examples
  exact ⟨-d,g.reverse,fun i j lt => neg_lt_neg (e j i lt)⟩

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Sequence4.preserves
#print axioms MHDFourCusp.MHD.General.OnePeak.place_balanced
#print axioms MHDFourCusp.MHD.General.OnePeak.Five.examples
#print axioms MHDFourCusp.MHD.General.OnePeak.Ten.examples

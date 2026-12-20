import BranchSystem
import CartesianSystem

/-!
# The symmetric system used in the slab comparison

Restrict the states to a compact subset of the physical domain. The
ordering of the spatial directions and the symmetrized fluxes do not
depend on how many derivatives we estimate. We take the comparison
order equal to the order needed for pointwise control.
-/
namespace Cusp.Cartesian
open Set Filter Chain
open scoped Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E]

section
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E} {R : ℝ}

theorem slab_system (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    (sys : Branch.Symmetric A D B Ω) (compact : IsCompact H) (safe : H ⊆ Ω) :
    ∃ (dir : Fin (n+1) → Index n) (C : Fin (n+1) → E → E →L[ℝ] E)
      (F : Fin (n+1) → E → LocalEnergy.Form E),
      (∀ j, spatial n (Pi.single j 1) = e (dir j)) ∧
      (∀ z : E, ∀ d : Index n → E, (∑ j, C j z (d (dir j))) =
        A z (d (some 0)) + ∑ i : Fin n, D i z (d (some i.succ))) ∧
      ∃ s : Reg.System e none dir C B F (Weights.sob (n+1)) (Weights.sob (n+1)), s.W = H := by
  obtain ⟨dir,C,F,normal,law,s,hW⟩ :=
    Reg.physical_system (axes hr period hp) (axes_inj hr period hp) (directions D) A H B compact
      (fun z hz => sys.metric z (safe hz)) (fun z hz => sys.positive z (safe hz))
      (fun z hz => sys.symmetry z (safe hz)) (fun z hz => sys.longitudinal z (safe hz))
      (fun i z hz => sys.transverse i z (safe hz)) (fun z hz => sys.adjA z (safe hz))
      (fun i z hz => sys.adjD i z (safe hz))
  exact ⟨dir,C,F,normal,law,{s with order := by omega},hW⟩

end

variable [NormedSpace ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {dir : Fin (n+1) → Index n} {C : Fin (n+1) → E → E →L[ℝ] E}
  {U : Space n → E} {x : Space n} {u v : ℝ}

theorem slab_solves (law : ∀ z : E, ∀ d : Index n → E, (∑ j, C j z (d (dir j))) =
      A z (d (some 0)) + ∑ i : Fin n, D i z (d (some i.succ)))
    (eqn : ∀ᶠ y in 𝓝 x, equation A D U y) :
    Reg.Solves e none dir C U x := by
  filter_upwards [eqn] with y hy
  rw [law (U y) (fun i => directional e i U y),← add_assoc]
  exact hy

theorem slab_solves_on (law : ∀ z : E, ∀ d : Index n → E, (∑ j, C j z (d (dir j))) =
      A z (d (some 0)) + ∑ i : Fin n, D i z (d (some i.succ)))
    (eqn : ∀ y, time n y ∈ Ioo u v → equation A D U y) (hx : time n x ∈ Ioo u v) :
    Reg.Solves e none dir C U x := by
  apply slab_solves law
  filter_upwards [(time n).continuous.continuousAt (x := x) |>.eventually
    (isOpen_Ioo.mem_nhds hx)] with y hy
  exact eqn y hy

end Cusp.Cartesian

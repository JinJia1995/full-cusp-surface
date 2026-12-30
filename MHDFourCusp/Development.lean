import MHDFourCusp.Rest
import FullCuspMaximal

/-!
# The common MHD development

A solution on the periodic lift has the full physical propagation cone.
A choice of one magnetosonic family plays no role in this section.
The initial datum uses a function of the spatial variables alone.
-/

set_option autoImplicit false
namespace MHDFourCusp.Cauchy
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open Set Filter
open scoped Topology
noncomputable section

abbrev Field := Space 2 → MHD.State
abbrev Datum := ℝ → Y 2 → MHD.State

def initial (ε : ℝ) (ξ : Datum) : Datum :=
  fun x y => MHD.data ε x + ξ x y

def lift (g : Datum) : Field := fun z => g (longitudinal 2 z) (transverse z)

def problem (W : Set MHD.State) (g : Datum) : Problem 2 MHD.State :=
  FullClock.physicalProblem MHD.longitudinal MHD.transverse MHD.metric W (lift g)

variable {W : Set MHD.State} {g : Datum}

@[simp] theorem initial_value (W : Set MHD.State) (g : Datum) (x : ℝ) (y : Y 2) :
    (problem W g).g (event 0 x y) = g x y := by
  change lift g _ = _
  simp [lift]

theorem periods (i : Fin 2) : (problem W g).period i = 2 * Real.pi := rfl

theorem cone (u : MHD.State) :
    (problem W g).B u = propagation (problem W g) MHD.metric u := rfl

theorem compatible (hw : IsOpen W) (hp : W ⊆ MHD.Ω) :
    Compatible (problem W g) :=
  compatible_intrinsic (MHD.symmetric_on hw hp) (fun u _ => cone u)

/-- A single development, for instance a short slab, supplies nonemptiness.
The domain of the greatest development is independent of that witness. -/
theorem maximal (hw : IsOpen W) (hp : W ⊆ MHD.Ω) (d₀ : Development (problem W g)) :
    ∃ d : Development (problem W g), Greatest d ∧ d.dom = unionDom (problem W g) ∧
      d.sol = unionSol (problem W g) ∧
      ∀ f : Development (problem W g), Greatest f →
        d.dom = f.dom ∧ EqOn d.sol f.sol d.dom := by
  have C : Compatible (problem W g) := compatible hw hp
  exact ⟨greatest C d₀, greatest_property C d₀, rfl, rfl,
    fun _ hf => greatest_unique (greatest_property C d₀) hf⟩

/-- In particular the same solution realizes every member of an arbitrary
collection of incoming developments. The index can include the label y. -/
theorem simultaneous {ι : Type} [Nonempty ι] (hw : IsOpen W) (hp : W ⊆ MHD.Ω)
    (pieces : ι → Development (problem W g)) :
    ∃ d : Development (problem W g), Greatest d ∧
      ∀ i, (pieces i).dom ⊆ d.dom ∧ EqOn d.sol (pieces i).sol (pieces i).dom := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨d, hd, _⟩ := maximal hw hp (pieces i)
  exact ⟨d, hd, fun j => hd (pieces j)⟩

end
end MHDFourCusp.Cauchy

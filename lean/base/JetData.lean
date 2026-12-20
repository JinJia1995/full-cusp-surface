import CellBall
import CellWeak
import PlaneCell

/-!
# Admissible spatial derivatives at the initial time

The datum is a family of L² classes indexed by the spatial words.
Membership in the closure is expressed without a smallness constraint
on the approximating traces. A bound on the limit suffices, including
equality at the boundary of the closed ball. At radius zero we take
the constant sequence of plane data.
-/
namespace Cusp.StripNorm
open Filter MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {K W : Set (Q ι E)}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}


variable {R P D₀ r : ℝ} {q₁ q₂ : Point n} {N : ℕ} {base : D → E}
  {ax : Axes e t a y θ l lo up R}

def SupportedJets (ax : Axes e t a y θ l lo up R) (N : ℕ) (q₁ q₂ : Point n)
    (P D₀ : ℝ) (base : D → E) (J : List κ → Lp E 2 (Cell.cellVolume q₁ q₂)) : Prop :=
  ∃ (u : ℕ → D → E) (sm : ∀ i, ContDiff ℝ ∞ (u i)),
    (∀ i x, θ x = 0 → D₀ ≤ |l x-P| → u i x = base x) ∧
    (∀ i j, Function.Periodic (u i) (ax.period j)) ∧
    ∀ β ∈ Cell.spatialWords t (N+1), Tendsto (fun i =>
      Reg.smoothJet e q₁ q₂ (Axes.origin e t) ax.L 0 (u i) (sm i) β) atTop (𝓝 (J β))

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem SupportedJets.closed_ball {J : List κ → Lp E 2 (Cell.cellVolume q₁ q₂)}
    (data : SupportedJets ax N q₁ q₂ P D₀ base J)
    (hb : ContDiff ℝ ∞ base) (per : ∀ j, Function.Periodic base (ax.period j))
    (hr : 0 ≤ r)
    (bound : (∑ β ∈ Cell.spatialWords t (N+1),
      ‖J β - Reg.smoothJet e q₁ q₂ (Axes.origin e t) ax.L 0 base hb β‖^2) ≤ r^2) :
    ∃ (g : ℕ → D → E) (sm : ∀ i, ContDiff ℝ ∞ (g i)),
      (∀ i x, θ x = 0 → D₀ ≤ |l x-P| → g i x = base x) ∧
      (∀ i j, Function.Periodic (g i) (ax.period j)) ∧
      (∀ i, Reg.mass e t N q₁ q₂ (Axes.origin e t) ax.L (g i) base 0 ≤ r^2) ∧
      (∀ β ∈ Cell.spatialWords t (N+1), Tendsto (fun i =>
        Reg.smoothJet e q₁ q₂ (Axes.origin e t) ax.L 0 (g i) (sm i) β) atTop (𝓝 (J β))) := by
  rcases hr.eq_or_lt with zero | pos
  · subst r
    refine ⟨fun _ => base,fun _ => hb,fun _ _ _ _ => rfl,fun _ => per,?_,?_⟩
    · intro i
      rw [Reg.mass_eq_jet_sum e t N q₁ q₂ (Axes.origin e t) ax.L 0 base base hb hb]
      simp
    · intro β hβ
      let H := Reg.smoothJet e q₁ q₂ (Axes.origin e t) ax.L 0 base hb
      have small : ‖J β - H β‖^2 ≤ (0:ℝ)^2 :=
        (Finset.single_le_sum (f := fun a => ‖J a - H a‖^2) (fun _ _ => sq_nonneg _) hβ).trans bound
      have eq : J β = H β := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [small]))
      rw [eq]
      exact tendsto_const_nhds
  obtain ⟨u,hu,out,period,jets⟩ := data
  obtain ⟨g,hg,⟨c,eq⟩,small,lim⟩ :=
    Reg.cell_ball e t N q₁ q₂ (Axes.origin e t) ax.L 0 u hu J jets base hb pos bound
  refine ⟨g,hg,?_,?_,small,lim⟩
  · intro i x hx far
    rw [eq,out i x hx far,sub_self,smul_zero,add_zero]
  · intro i j x
    rw [eq,eq,period i j x,per j x]

end
end Cusp.StripNorm

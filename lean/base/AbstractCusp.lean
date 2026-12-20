import BranchSolve
import BranchRegion
import CartesianSystem
import CartesianResponse
import TerminalCusp

/-!
# Cusp formation for a smooth family of initial data

The hypotheses concern the physical system and a single plane wave.
All eigenvectors, speeds and neighborhoods used in the proof are
constructed here. The local Cauchy hypothesis refers only to the original
Cartesian system. The tube radius and the constants are
uniform for all sufficiently small parameters. The path and its endpoint
may depend on the parameter.
-/
namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

theorem Symmetric.assemble (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hd : 2 ≤ n+1) :
    ∃ b : Normal.Symbols (Fin n) E, b.D = D ∧
      ∃ K W : Set (Frame.Q (Fin n) E), Nonempty (Problem b (fun z => B z.1) A K W f w x₀ Ω) := by
  obtain ⟨b,dir,datum,matrix,near⟩ := sys.branch prof
  exact ⟨b,dir,sys.problem prof hd b dir datum matrix near⟩

set_option maxHeartbeats 2600000 in
theorem Symmetric.response (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hd : 2 ≤ n+1) :
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    localTheory hr period hp A D Ω f →
    ∀ P D₀ : ℝ, ∀ F : ℝ → Point n → E, ContDiff ℝ ∞ (Function.uncurry F) →
    (∀ z, F 0 z = f (z 0)) →
    (∀ r z, D₀ ≤ |z 0-P| → F r z = f (z 0)) →
    (∀ r, ∀ i : Fin n, Function.Periodic (F r) (period i • (Pi.single i.succ 1 : Point n))) →
    ∃ t₀ r₀ C ε m M H Lp : ℝ,
    0 < t₀ ∧ t₀ < Plane.T w x₀ ∧ 0 < r₀ ∧ 0 < C ∧
    0 < ε ∧ 0 < m ∧ 0 < M ∧ 0 < H ∧ 0 < Lp ∧
    ∀ r : ℝ, |r| ≤ r₀ →
    ∃ (T : ℝ) (U : Space n → E),
      t₀ < T ∧ |T-Plane.T w x₀| ≤ C*|r| ∧
      (∀ z, U (spatial n z) = F r z) ∧
      (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
      (∀ x, time n x ∈ Ico 0 T → U x ∈ Ω ∧ ContDiffAt ℝ ∞ U x ∧ equation A D U x) ∧
      maximal period A D Ω (lift (F r)) T U ∧
      TerminalCusp hr period hp U t₀ T ε m M H Lp := by
  obtain ⟨b,dir,K,W,⟨problem⟩⟩ := sys.assemble prof hd
  subst D
  obtain ⟨R,hr,run⟩ := problem.response
  refine ⟨R,hr,?_⟩
  intro period hp lc P D₀ F smooth zero tail per
  obtain ⟨t₀,r₀,C,ε,m,M,H,Lp,ht,lt,hr₀,hC,hε,hm,hM,hH,hL,solve⟩ :=
    run period hp (localTheory.apply (b := b) lc) P D₀ F smooth zero tail per
  refine ⟨t₀,r₀,C,ε,m,M,H,Lp,ht,lt,hr₀,hC,hε,hm,hM,hH,hL,?_⟩
  intro r small
  obtain ⟨T,U,late,err,trace,periodic,sol,life,path,_⟩ := solve r small
  refine ⟨T,U,late,err,trace,?_,sol,physical_maximal life,terminal_cusp path late hε hm⟩
  intro i
  rw [← axes_period hr period hp]
  exact periodic i

end
end Cusp.Branch

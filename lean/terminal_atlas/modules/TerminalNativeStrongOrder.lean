import TerminalNativeStrongSobolev
import FiniteCauchy
import StrongSobolev

/-!
# The finite order cusp theorem with spatial Sobolev convergence

The higher derivatives are recovered from the equation and the original
initial jets. The local input is uniform smooth existence. No estimate
for the dependence of the solutions on the initial data is assumed.
-/
namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 6800000 in
theorem Symmetric.strong_order_terminal_atlas (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hd : 2 ≤ n+1) :
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    localExistence hr period hp A D Ω f →
    ∃ σ : ℝ, 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let T₀ := Plane.T w x₀
    let s := T₀-τ
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ H : Set E, IsCompact H ∧ H ⊆ Ω ∧ ∃ η C ε m M J₀ Lp : ℝ,
    0 < η ∧ 0 < C ∧ 0 < ε ∧ 0 < m ∧ 0 < M ∧ 0 < J₀ ∧ 0 < Lp ∧
    ∀ Z : List (Fin (n+1)) → Point n → E, WeakPerturbation N period P D₀ Z →
    let size := Real.sqrt (∑ α ∈ words (Fin (n+1)) (N+1),
      ∫ x in supportCell period P D₀, ‖Z α x‖^2)
    size ≤ η →
    ∃ (T : ℝ) (U : Space n → E),
      T ∈ Ico (s+τ/2) (T₀+τ) ∧ |T-T₀| ≤ C*size ∧
      (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
      (∀ᵐ z ∂volume, U (spatial n z) = f (z 0) + Z [] z) ∧
      (∀ x, time n x = 0 → D₀ ≤ |Cartesian.longitudinal n x-P| →
        U x = f (Cartesian.longitudinal n x)) ∧
      (∀ x, time n x ∈ Ico 0 T → U x ∈ H) ∧
      (∀ x, time n x ∈ Ico 0 T → ContinuousWithinAt U {y | 0 ≤ time n y} x) ∧
      (∀ x, time n x ∈ Ioo 0 T → ContDiffAt ℝ 1 U x ∧ equation A D U x) ∧
      ContDiffOn ℝ 1 U {x | time n x ∈ Ico 0 T} ∧ RightRegular A D T U ∧
      ClassicalLifespan period A D Ω T U ∧ TerminalCusp hr period hp U s T ε m M J₀ Lp ∧
      StrongApproximation hr period hp A D f N P D₀ T U ∧ TerminalCuspAtlas hr period hp U T := by
  obtain ⟨R,hr,run⟩ := sys.strong_sobolev_terminal_atlas prof hd
  refine ⟨R,hr,?_⟩
  intro period hp lc
  obtain ⟨σ,hσ,lt,short⟩ := run period hp lc
  refine ⟨σ,hσ,lt,?_⟩
  intro τ hτ small T₀ s
  obtain ⟨N₀,choose⟩ := short τ hτ small
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨_,_,_,_,_,H,_,compact,safe,_,_,_,_,_,η,C,ε,m,M,J₀,Lp,
    hη,hC,hε,hm,hM,hJ,hL,solve⟩ := choose N hN P D₀
  refine ⟨H,compact,safe,η,C,ε,m,M,J₀,Lp,hη,hC,hε,hm,hM,hJ,hL,?_⟩
  intro Z data size bound
  obtain ⟨T,U,life,error,per,trace,out,states,cont,eqn,rightJet,largest,path,_,_,_,regular,atlas,_⟩ :=
    solve Z data bound
  exact ⟨T,U,life,error,per,trace,out,states,cont,eqn,rightJet.contDiff,rightJet,largest,path,regular,atlas⟩

end Cusp.Branch

#print axioms Cusp.Branch.Symmetric.strong_order_terminal_atlas

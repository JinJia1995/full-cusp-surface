import AbstractEstimates

/-!
# Maximal smooth development in physical coordinates

Project the estimate theorem to the initial value problem. The constants,
including the radius and the lifespan coefficient, remain uniform on
the chosen ball. The reference chart no longer occurs in the statement.
-/
namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 3600000 in
theorem Symmetric.smooth (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) (hd : 2 ≤ n+1) :
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    localTheory hr period hp A D Ω f →
    ∃ σ : ℝ, 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let T₀ := Plane.T w x₀
    let s := T₀-τ
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ a b : Point n, a 0 < P-D₀ ∧ P+D₀ < b 0 ∧
      (∀ i : Fin n, b i.succ-a i.succ = period i) ∧
    ∃ η C ε m M H Lp : ℝ,
    0 < η ∧ 0 < C ∧ 0 < ε ∧ 0 < m ∧ 0 < M ∧ 0 < H ∧ 0 < Lp ∧
    ∀ h : Point n → E, ContDiff ℝ ∞ h →
    (∀ z, D₀ ≤ |z 0-P| → h z = 0) →
    (∀ i : Fin n, Function.Periodic h (period i • (Pi.single i.succ 1 : Point n))) →
    let size := Real.sqrt (initialMass N a b h)
    size ≤ η →
    ∃ (T : ℝ) (U : Space n → E),
      T ∈ Ico (s+τ/2) (T₀+τ) ∧ |T-T₀| ≤ C*size ∧
      (∀ z, U (spatial n z) = f (z 0) + h z) ∧
      (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
      (∀ x, time n x ∈ Ico 0 T → U x ∈ Ω ∧ ContDiffAt ℝ ∞ U x ∧ equation A D U x) ∧
      maximal period A D Ω ((f ∘ Cartesian.longitudinal n) + lift h) T U ∧
      TerminalCusp hr period hp U s T ε m M H Lp := by
  obtain ⟨_,_,ref,_,_,run⟩ := sys.estimates prof hd
  refine ⟨ref.r,ref.width,?_⟩
  intro period hp lc
  obtain ⟨σ,hσ,hs,short⟩ := run period hp lc
  refine ⟨σ,hσ,hs,?_⟩
  intro τ hτ small T₀ s
  obtain ⟨N₀,choose⟩ := short τ hτ small
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨a,b,left,right,width,_,η,C,ε,m,M,H,Lp,_,_,hη,hC,hε,hm,hM,hH,hL,solve⟩ :=
    choose N hN P D₀
  refine ⟨a,b,left,right,width,η,C,ε,m,M,H,Lp,hη,hC,hε,hm,hM,hH,hL,?_⟩
  intro h reg tail per size bound
  obtain ⟨T,U,life,err,trace,periodic,sol,long,path,_⟩ := solve h reg tail per bound
  exact ⟨T,U,life,err,trace,periodic,sol,long,path⟩

end
end Cusp.Branch

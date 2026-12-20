import StrongCauchy
import FriedrichsNativeRegularStep

namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm MeasureTheory
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

local notation "n" => (2 : ℕ)

theorem Symmetric.native_localExistence3 (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    {R : ℝ} (hr : 0 < R) (period : Fin 2 → ℝ) (hp : ∀ i, 0 < period i) :
    localExistence hr period hp A D Ω f := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  intro G H hG hGΩ hH hHG C hC
  obtain ⟨r,hr,J,hJ,hJG,T,_,hs⟩ := Cusp.LocalConstruction.native_regular_step hr period hp
    A D B sys hG hGΩ hH hHG f prof.smooth prof.stationary C hC
  exact ⟨r,hr,J,hJ,hJG,T,hs⟩

set_option maxHeartbeats 6800000 in
theorem Symmetric.strong_order_native3 (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) :
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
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
      StrongApproximation hr period hp A D f N P D₀ T U := by
  obtain ⟨R,hr,run⟩ := sys.strong_order prof (by decide : 2 ≤ 2+1)
  exact ⟨R,hr,fun period hp => run period hp (sys.native_localExistence3 prof hr period hp)⟩

end Cusp.Branch
#print axioms Cusp.Branch.Symmetric.native_localExistence3
#print axioms Cusp.Branch.Symmetric.strong_order_native3

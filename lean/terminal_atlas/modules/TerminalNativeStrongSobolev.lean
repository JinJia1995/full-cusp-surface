import TerminalNativeFiniteDevelopment
import FiniteDevelopment
import StrongFlow
import StrongTrace

/-!
# Independence of the approximations in both solution classes

An arbitrary competing jet development need not extend smoothly into
the past. Its gradients on positive slices are bounded locally up to
time zero. Each development therefore lies in the physical comparison
class, and each has a singular path. The two lifespan inequalities
give equality. The initial comparison uses only the empty word.
-/
namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

open MeasureTheory

set_option maxHeartbeats 9000000 in
theorem Symmetric.strong_sobolev_terminal_atlas (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) (hd : 2 ≤ n+1) :
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    localExistence hr period hp A D Ω f →
    ∃ σ : ℝ, 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let T₀ := Plane.T w x₀
    let s := T₀-τ
    let ax := axes hr period hp
    let μ := cylinderVolume hr period hp
    let g₀ := f ∘ Cartesian.longitudinal n
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ (k : ℕ) (L c : ℝ) (pre aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N L)
      (H : Set E), 0 < c ∧ IsCompact H ∧ H ⊆ Ω ∧
      pre.lo 0 < P-D₀ ∧ P+D₀ < pre.up 0 ∧
      (∀ i : Fin n, pre.up i.succ-pre.lo i.succ = period i) ∧
      pre.Compatible (some 0) (fun i : Fin n => some i.succ) (directions D) A ∧
      aux.Compatible (some 0) (fun i : Fin n => some i.succ) (directions D) A ∧
    ∃ η C ε m M J₀ Lp : ℝ,
    0 < η ∧ 0 < C ∧ 0 < ε ∧ 0 < m ∧ 0 < M ∧ 0 < J₀ ∧ 0 < Lp ∧
    ∀ (Z : List (Fin (n+1)) → Point n → E) (data : WeakPerturbation N period P D₀ Z),
    let size := Real.sqrt (∑ α ∈ words (Fin (n+1)) (N+1),
      ∫ x in supportCell period P D₀, ‖Z α x‖^2)
    size ≤ η →
    let J := data.rows pre.lo pre.up f prof.smooth
    ∃ (T : ℝ) (U : Space n → E),
      T ∈ Ico (s+τ/2) (T₀+τ) ∧ |T-T₀| ≤ C*size ∧
      (∀ i, Function.Periodic U (period i • e (some i.succ))) ∧
      (∀ᵐ z ∂volume, U (spatial n z) = f (z 0) + Z [] z) ∧
      (∀ x, time n x = 0 → D₀ ≤ |Cartesian.longitudinal n x-P| → U x = g₀ x) ∧
      (∀ x, time n x ∈ Ico 0 T → U x ∈ H) ∧
      (∀ x, time n x ∈ Ico 0 T → ContinuousWithinAt U {y | 0 ≤ time n y} x) ∧
      (∀ x, time n x ∈ Ioo 0 T → ContDiffAt ℝ 1 U x ∧ equation A D U x) ∧
      RightRegular A D T U ∧
      ClassicalLifespan period A D Ω T U ∧
      TerminalCusp hr period hp U s T ε m M J₀ Lp ∧
      Reg.WeakCell e none N pre.lo pre.up (Axes.origin e none) (spatial n) 0 U J ∧
      ClassicalDevelopment ax pre aux μ g₀ H c P D₀ J T U ∧
      JetDevelopment ax pre aux μ g₀ H c P D₀ J T U ∧
      StrongApproximation hr period hp A D f N P D₀ T U ∧
      TerminalCuspAtlas hr period hp U T ∧
      ∀ (J' : List (Index n) → MeasureTheory.Lp E 2 (Cell.cellVolume pre.lo pre.up)) T' U',
        (⇑(J' []) =ᵐ[Cell.cellVolume pre.lo pre.up] fun z => f (z.val 0) + Z [] z.val) →
        JetDevelopment ax pre aux μ g₀ H c P D₀ J' T' U' →
        T = T' ∧ ∀ x, time n x ∈ Ico 0 T → U x = U' x := by
  obtain ⟨R,hr,run⟩ := sys.finite_development_terminal_atlas prof hd
  refine ⟨R,hr,?_⟩
  intro period hp lc
  obtain ⟨σ,hσ,lt,short⟩ := run period hp lc
  refine ⟨σ,hσ,lt,?_⟩
  intro τ hτ small T₀ s ax μ g₀
  obtain ⟨N₀,choose⟩ := short τ hτ small
  refine ⟨max N₀ (2*Weights.sob (n+1)+2),?_⟩
  intro N hN P D₀
  obtain ⟨old,room⟩ := max_le_iff.mp hN
  obtain ⟨k,L,c,pre,aux,H,hc,compact,safe,left,right,width,geo,law,η,C,ε,m,M,J₀,Lp,
    hη,hC,hε,hm,hM,hJ,hL,solve⟩ := choose N old P D₀
  refine ⟨k,L,c,pre,aux,H,hc,compact,safe,left,right,width,geo,law,
    η,C,ε,m,M,J₀,Lp,hη,hC,hε,hm,hM,hJ,hL,?_⟩
  intro Z data size bound J
  obtain ⟨T,U,life,error,per,trace,out,states,cont,eqn,rightJet,largest,path,cell,dev,atlas,_⟩ :=
    solve Z data bound
  obtain ⟨jets,regular⟩ := strong_development (p := directions D) sys prof law compact safe hc
    room width left right dev
  refine ⟨T,U,life,error,per,trace,out,states,cont,eqn,rightJet,largest,path,cell,
    dev,jets,regular,atlas,?_⟩
  intro J' T' U' eq other
  obtain ⟨per',out',cell'⟩ := jet_trace hr hp other
  have physical : ∀ᵐ z ∂Cell.cellVolume pre.lo pre.up,
      U' (spatial n z.val) = f (z.val 0) + Z [] z.val := by
    simpa only [Reg.liftCell,Axes.origin,zero_smul,zero_add] using cell'.1.symm.trans eq
  have trace' := data.cylinder_trace hp pre.lo pre.up width left right f U' per' out' physical
  have initial : ∀ᵐ z ∂volume, U (spatial n z) = U' (spatial n z) := by
    filter_upwards [trace,trace'] with z h h'
    exact h.trans h'.symm
  have largest' := jet_lifespan hr hp (p := directions D) sys prof law compact safe hc other
  have le := (largest.2.2 T' largest'.1 U' largest'.2.1 initial).1
  obtain ⟨ge,agree⟩ := largest'.2.2 T largest.1 U largest.2.1
    (initial.mono fun _ h => h.symm)
  exact ⟨le_antisymm ge le,fun x hx => (agree x hx).symm⟩

end
end Cusp.Branch

#print axioms Cusp.Branch.Symmetric.strong_sobolev_terminal_atlas

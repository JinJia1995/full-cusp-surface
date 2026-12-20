import AbstractSmooth
import SobolevCusp

/-!
# Distributional initial derivatives and the first singularity

All data are specified in physical space. The side lengths, local
regions and constants used for uniqueness are fixed before the data.
The proof gives a continuous right trace as well as the almost
everywhere identification of the initial values. Continuous dependence
enters in passing to a common limit of the smooth approximations.
-/
namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

open MeasureTheory

set_option maxHeartbeats 5000000 in
theorem Symmetric.sobolev (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) (hd : 2 ≤ n+1) :
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    localTheory hr period hp A D Ω f → localDependence hr period hp A D Ω f →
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
      TerminalCusp hr period hp U s T ε m M J₀ Lp ∧
      Reg.WeakCell e none N pre.lo pre.up (Axes.origin e none) (spatial n) 0 U J ∧
      JetDevelopment ax pre aux μ g₀ H c P D₀ J T U ∧
      ∀ (J' : List (Index n) → MeasureTheory.Lp E 2 (Cell.cellVolume pre.lo pre.up)) T' U',
        (⇑(J' []) =ᵐ[Cell.cellVolume pre.lo pre.up] fun z => f (z.val 0) + Z [] z.val) →
        JetDevelopment ax pre aux μ g₀ H c P D₀ J' T' U' →
        T = T' ∧ ∀ x, time n x ∈ Ico 0 T → U x = U' x := by
  obtain ⟨b,dir,K,W,⟨problem⟩⟩ := sys.assemble prof hd
  subst D
  obtain ⟨ref,_,run⟩ := problem.sobolev
  refine ⟨ref.r,ref.width,?_⟩
  intro period hp lc dep
  obtain ⟨σ,hσ,hs,short⟩ := run period hp (localTheory.apply (b := b) lc)
    (localDependence.apply (b := b) dep)
  refine ⟨σ,hσ,hs.trans_lt ref.time,?_⟩
  intro τ hτ small T₀ s ax μ g₀
  obtain ⟨N₀,choose⟩ := short τ hτ small
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨k,L,pre,aux,H,compact,safe,left,right,width,geo,geo₂,_,δ,ξ₀,ε,m,M,J₀,Lp,
    _,_,hδ,hξ,hε,hm,hM,hJ,hL,solve⟩ := choose N hN P D₀
  obtain ⟨η,C,hη,hC,radius⟩ := data_radius hδ hξ
  refine ⟨k,L,ref.c,pre,aux,H,ref.positive,compact,safe,left,right,?_,geo,geo₂,
    η,C,ε/2,m,M,J₀,Lp,hη,hC,half_pos hε,hm,hM,hJ,hL,?_⟩
  · intro i
    simpa only [lower,upper,Fin.cases_succ,sub_zero] using width i.succ (Fin.succ_ne_zero _)
  intro Z data size bound J
  obtain ⟨ξ,hn,hx,mass,err⟩ := radius _ bound
  obtain ⟨T,U,life,_,error,periods,trace,cell,stay,sol,exterior,path,_,dev,unique,_⟩ :=
    solve ξ hn hx Z data mass
  have late := (lt_add_of_pos_right s (half_pos hτ)).trans_le life.1
  refine ⟨T,U,life,error.trans_eq err,?_,trace,exterior,stay,?_,sol,
    terminal_cusp path late (half_pos hε) hm,cell,dev,unique⟩
  · intro i
    rw [← axes_period ref.width period hp]
    exact periods i
  obtain ⟨_,_,_,_,_,_,_,_,_,limit,_⟩ := dev
  exact limit.continuous

end
end Cusp.Branch

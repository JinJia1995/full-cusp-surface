import TerminalAtlas
import TerminalExteriorHandoff
import RightTrace
import AbstractEstimates
import SobolevDensity
import CylinderData
import PrefixCusp
import LocalExistence
import ClassicalLifespan

/-!
# The finite order theorem for a simple compressive family

Smooth local existence is the only input about the evolution.
The plane profile and the physical symbol determine the time window.
The order, the support interval and the perturbation are chosen after
that window. We first keep the information about all initial jets and
then state the conclusion using only the physical variables.
-/
namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

open MeasureTheory

set_option maxHeartbeats 23000000 in
theorem Symmetric.finite_development_terminal_atlas (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) (hd : 2 ≤ n+1) :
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
      TerminalCuspAtlas hr period hp U T ∧
      ∀ (J' : List (Index n) → MeasureTheory.Lp E 2 (Cell.cellVolume pre.lo pre.up)) T' U',
        (⇑(J' []) =ᵐ[Cell.cellVolume pre.lo pre.up] fun z => f (z.val 0) + Z [] z.val) →
        ClassicalDevelopment ax pre aux μ g₀ H c P D₀ J' T' U' →
        T = T' ∧ ∀ x, time n x ∈ Ico 0 T → U x = U' x := by
  obtain ⟨b,dir,K,W,⟨problem⟩⟩ := sys.assemble prof hd
  subst D
  obtain ⟨Mtest,Htest,test⟩ := uniform_test problem.p (fun z hz =>
    (problem.hs z hz).continuousAt.continuousWithinAt) problem.pos problem.symm
  obtain ⟨ref,run⟩ :=
    StripNorm.prefix_cusp_keep_graphs_exterior (e := @e n) (t := none) (a := some 0)
      (y := fun i : Fin n => some i.succ) (θ := time n) (l := Cartesian.longitudinal n)
      problem.wave problem.tail problem.stationary problem.laws problem.hs problem.pos
      problem.symm (contDiff_norm_sq ℝ) problem.hd problem.p problem.hv problem.hadj
      problem.room Ω problem.ho problem.proj problem.inside problem.B₀ problem.hB₀
      problem.pos₀ problem.sym₀ problem.hA problem.hD problem.adjA problem.adjD
  refine ⟨ref.r,ref.width,?_⟩
  intro period hp lc
  obtain ⟨σ,hσ,hs,short⟩ := run (axes ref.width period hp) (axes_inj ref.width period hp)
    (axes_span ref.width period hp) (cylinderVolume ref.width period hp)
    (lc.compact_theory (p := b) sys)
    (fun sub law => prefix_convergence ref.width hp (p := b) sys prof sub law)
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
  have jets := data.supported ref.width hp pre.lo pre.up f prof.smooth
  have trace := data.trace pre.lo pre.up f prof.smooth
  have periods (j : Fin n) : pre.up j.succ - pre.lo j.succ = period j := by
    simpa only [lower,upper,Fin.cases_succ,sub_zero] using width j.succ (Fin.succ_ne_zero _)
  have energy := (data.cylinder_mass hp pre.lo pre.up periods left right f prof.smooth).le.trans mass
  obtain ⟨T,U,life,_,error,cell,stay,sol,exterior,path,dev,cont,family,unique⟩ :=
    solve ξ hn hx J jets energy
  have late := (lt_add_of_pos_right s (half_pos hτ)).trans_le life.1
  have onCell : ∀ᵐ z ∂Cell.cellVolume pre.lo pre.up,
      U (spatial n z.val) = f (z.val 0) + Z [] z.val := by
    simpa only [Reg.liftCell,Axes.origin,zero_smul,zero_add] using cell.1.symm.trans trace
  have per (i : Fin n) : Function.Periodic U (period i • e (some i.succ)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,limit,_⟩ := dev
    rw [← axes_period ref.width period hp]
    exact limit.per i
  have flow : ClassicalFlow period A b.D Ω T U := by
    intro q hq
    exact ⟨H,compact,safe,development_slab ref.width hp prof ref.positive dev
      per stay cont sol q hq.1 hq.2⟩
  have regular := development_right ref.width hp (p := b) sys prof compact safe
    ref.positive geo₂ stay dev
  have hs₀ : 0 < s := sub_pos.mpr (small.trans_lt (hs.trans_lt ref.time))
  refine ⟨T,U,life,error.trans_eq err,per,?_,exterior,stay,cont,sol,regular,
    flow.lifespan sys hs₀ late path,terminal_cusp path late (half_pos hε) hm,cell,dev,?_,?_⟩
  · exact data.cylinder_trace hp pre.lo pre.up periods left right f U per exterior onCell
  · obtain ⟨win,Tᵢ,Uᵢ,Fᵢ,fᵢ,hlim,main,app,limit,hpos,hTᵢ,jets',
        d,Dext,outer,Yext,hd',hsep,htol,hcut,hy,hper,hslab,hfar⟩ := family
    exact terminal_cusp_atlas_from_approximation ref.width hp problem.wave prof test problem.p.compact
      hpos hTᵢ hlim late life.2.le hn htol error main limit jets' hd' hsep hcut hy hper hslab hfar
  · intro J' T' U' eq other
    exact unique J' T' U' (MeasureTheory.Lp.ext (eq.trans trace.symm)) other

end
end Cusp.Branch

#print axioms Cusp.Branch.Symmetric.finite_development_terminal_atlas

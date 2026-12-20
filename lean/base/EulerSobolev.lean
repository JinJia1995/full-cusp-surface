import EulerBuffer
import EulerFluid
import SobolevCusp

/-!
# Sobolev perturbations of a plane acoustic wave

The sign s can be either -1 or 1. The compact graph neighborhood,
the polarization and the symmetrizer are supplied by the Euler
calculation. We assume the local Cauchy theory and continuous dependence
on a bounded open set of states whose closure lies away from vacuum.
-/
namespace Cusp.Euler
open Cartesian Set Filter
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {κ s : ℝ}
open MeasureTheory Strip SimpleWave StripNorm

variable {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 4800000 in
theorem sobolev (hn : 2 ≤ n+1) (hk : 0 < κ) (hs : s^2 = 1) (U : State n)
    (hw : ContDiff ℝ ∞ w) (comp : Plane.Compression w x₀)
    (tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0)
    (positive : ∀ x, 0 < profile κ s U w x none) :
    ∃ Ω : Set (State n), IsOpen Ω ∧ IsCompact (closure Ω) ∧ closure Ω ⊆ states n ∧
    (∀ x, profile κ s U w x ∈ Ω) ∧
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ j, 0 < period j),
    let ax := axes hr period hp
    let m := cylinderVolume hr period hp
    let f := profile κ s U w
    let g₀ := f ∘ longitudinal n
    Reg.CauchyTheory ax (symbols n κ s) (C κ 0) Ω m g₀ →
    Reg.ContinuousDependence ax (symbols n κ s) (C κ 0) m g₀ Ω →
    ∃ σ : ℝ, 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar-τ
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ (k : ℕ) (L c : ℝ) (pre aux : Reg.Region e none (Axes.origin e none) (spatial n)
      (State n) k N L) (H : Set (State n)), IsCompact H ∧ H ⊆ Ω ∧
      0 < c ∧ pre.lo 0 < P-D₀ ∧ P+D₀ < pre.up 0 ∧
      (∀ i : Fin n, pre.up i.succ - pre.lo i.succ = period i) ∧
      pre.Compatible (some 0) (fun i : Fin n => some i.succ) (symbols n κ s) (C κ 0) ∧
      aux.Compatible (some 0) (fun i : Fin n => some i.succ) (symbols n κ s) (C κ 0) ∧
    ∃ δ ξ₀ ε m₀ M₀ B₁ Lp : ℝ,
    0 < δ ∧ 0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B₁ ∧ 0 < Lp ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
    ∀ (Z : List (Fin (n+1)) → Point n → State n) (data : WeakPerturbation N period P D₀ Z),
    (∑ α ∈ words (Fin (n+1)) (N+1), ∫ x in supportCell period P D₀, ‖Z α x‖^2) ≤ (ξ*δ)^2 →
    let J := data.rows pre.lo pre.up f (profile_smooth κ s U hw)
    ∃ (T : ℝ) (V : Space n → State n),
      T ∈ Ico (t₀+τ/2) (tstar+τ) ∧ |T-tstar| ≤ ξ/100 ∧
      (∀ j, Function.Periodic V (ax.period j)) ∧
      (∀ᵐ x ∂volume, V (spatial n x) = f (x 0) + Z [] x) ∧
      (∀ x, time n x ∈ Ico 0 T → V x ∈ H) ∧
      (∀ x, time n x ∈ Ioo 0 T → ContDiffAt ℝ 1 V x ∧ Equations κ V x ∧ Fluid κ V x) ∧
      JetDevelopment ax pre aux m g₀ H c P D₀ J T V ∧
      (∀ (J' : List (Index n) → MeasureTheory.Lp (State n) 2 (Cell.cellVolume pre.lo pre.up))
        T' V', (⇑(J' []) =ᵐ[Cell.cellVolume pre.lo pre.up] fun z => f (z.val 0) + Z [] z.val) →
        JetDevelopment ax pre aux m g₀ H c P D₀ J' T' V' →
        T = T' ∧ ∀ x, time n x ∈ Ico 0 T → V x = V' x) ∧
      SingularPath ax V t₀ T ε m₀ M₀ B₁ Lp ∧
      ∃ z : Icc (lower R) (upper R period), ∃ q : ℝ, |q| ≤ B₁ ∧ ∀ G : Space n → State n,
        ContDiffAt ℝ 1 G (ax.labelLine T z q) →
        ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z q), time n x ∈ Ioo t₀ T → G x = V x) := by
  obtain ⟨Ω,ho,hc,safe,K,⟨p⟩⟩ := bounded_problem hn hk hs U hw comp tail positive
  obtain ⟨ref,_,run⟩ := p.sobolev
  have range_in (x : ℝ) : profile κ s U w x ∈ Ω := by
    simpa only [one_smul,add_sub_cancel] using p.inside x 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨Ω,ho,hc,safe,range_in,ref.r,ref.width,?_⟩
  intro period hp ax m f g₀ lc dep
  obtain ⟨σ,hσ,hσr,short⟩ := run period hp lc dep
  refine ⟨σ,hσ,hσr.trans_lt ref.time,?_⟩
  intro τ hτ small tstar t₀
  obtain ⟨N₀,choose⟩ := short τ hτ small
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨k,L,pre,aux,H,compact,sub,hl,hr,width,geo,geo₂,_,δ,ξ₀,ε,m₀,M₀,B₁,Lp,_,_,hδ,hξ,hε,hm,hM,
    hB,hL,solve⟩ := choose N hN P D₀
  refine ⟨k,L,ref.c,pre,aux,H,compact,sub,ref.positive,hl,hr,?_,geo,geo₂,
    δ,ξ₀,ε/2,m₀,M₀,B₁,Lp,hδ,hξ,half_pos hε,hm,hM,hB,hL,?_⟩
  · intro i
    simpa only [lower,upper,Fin.cases_succ,sub_zero] using width i.succ (Fin.succ_ne_zero _)
  intro ξ h₁ h₂ Z data bound J
  obtain ⟨T,V,life,_,err,periodic,trace,_,stay,sol,_,path,no,dev,unique,_⟩ :=
    solve ξ h₁ h₂ Z data bound
  refine ⟨T,V,life,err,periodic,trace,stay,?_,dev,unique,path,no⟩
  intro x hx
  obtain ⟨diff,pde⟩ := sol x hx
  have eq := (equations κ s V x).mp pde
  have pos : 0 < V x none := safe (subset_closure (sub (stay x ⟨hx.1.le,hx.2⟩)))
  exact ⟨diff,eq,fluid hk pos (diff.differentiableAt le_rfl) eq⟩

end
end Cusp.Euler

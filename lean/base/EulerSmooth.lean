import EulerBuffer
import EulerFluid

/-!
# Smooth perturbations of a plane acoustic wave

The sign s can be either -1 or 1. The compact graph neighborhood,
the polarization and the symmetrizer are supplied by the Euler
calculation. We assume local existence and uniqueness on a bounded
open set of states whose closure lies away from vacuum.
-/
namespace Cusp.Euler
open Cartesian Set Filter
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {κ s : ℝ}
open MeasureTheory Strip SimpleWave StripNorm

variable {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 4800000 in
theorem smooth (hn : 2 ≤ n+1) (hk : 0 < κ) (hs : s^2 = 1) (U : State n)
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
    ∃ σ : ℝ, 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar-τ
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ a b : Point n, a 0 < P-D₀ ∧ P+D₀ < b 0 ∧
      (∀ i : Fin n, b i.succ - a i.succ = period i) ∧
    ∃ δ ξ₀ ε m₀ M₀ B₁ Lp : ℝ,
    0 < δ ∧ 0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B₁ ∧ 0 < Lp ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
    ∀ g : Space n → State n, ContDiff ℝ ∞ g →
    (∀ x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → g x = g₀ x) →
    (∀ i, Function.Periodic g (ax.period i)) →
    Reg.mass e none N a b (Axes.origin e none) (spatial n) g g₀ 0 ≤ (ξ*δ)^2 →
    ∃ (T : ℝ) (V : Space n → State n),
      T ∈ Ico (t₀+τ/2) (tstar+τ) ∧ |T-tstar| ≤ ξ/100 ∧
      (∀ j, Function.Periodic V (ax.period j)) ∧
      (∀ x, time n x = 0 → V x = g x) ∧
      (∀ x, time n x ∈ Ico 0 T → 0 < V x none ∧ ContDiffAt ℝ ∞ V x ∧
        Equations κ V x ∧ Fluid κ V x) ∧
      Reg.SmoothLifespan ax (symbols n κ s) (C κ 0) Ω g T V ∧
      SingularPath ax V t₀ T ε m₀ M₀ B₁ Lp ∧
      ∃ z : Icc (lower R) (upper R period), ∃ q : ℝ, |q| ≤ B₁ ∧ ∀ G : Space n → State n,
        ContDiffAt ℝ 1 G (ax.labelLine T z q) →
        ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z q), time n x ∈ Ioo t₀ T → G x = V x) := by
  obtain ⟨Ω,ho,hc,safe,K,⟨p⟩⟩ := bounded_problem hn hk hs U hw comp tail positive
  obtain ⟨ref,_,run⟩ := p.smooth
  have range_in (x : ℝ) : profile κ s U w x ∈ Ω := by
    simpa only [one_smul,add_sub_cancel] using p.inside x 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨Ω,ho,hc,safe,range_in,ref.r,ref.width,?_⟩
  intro period hp ax m f g₀ lc
  obtain ⟨σ,hσ,hσr,short⟩ := run period hp lc
  refine ⟨σ,hσ,hσr.trans_lt ref.time,?_⟩
  intro τ hτ small tstar t₀
  obtain ⟨N₀,choose⟩ := short τ hτ small
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨a,b,hl,hr,width,_,δ,ξ₀,ε,m₀,M₀,B₁,Lp,_,_,hδ,hξ,hε,hm,hM,hB,hL,solve⟩ :=
    choose N hN P D₀
  refine ⟨a,b,hl,hr,?_,δ,ξ₀,ε,m₀,M₀,B₁,Lp,hδ,hξ,hε,hm,hM,hB,hL,?_⟩
  · intro i
    simpa only [lower,upper,Fin.cases_succ,sub_zero] using width i.succ (Fin.succ_ne_zero _)
  intro ξ h₁ h₂ g hg supp per bound
  obtain ⟨T,V,life,_,err,trace,periodic,sol,maximal,path,no,_⟩ :=
    solve ξ h₁ h₂ g hg supp per bound
  refine ⟨T,V,life,err,periodic,trace,?_,maximal,path,no⟩
  intro x hx
  obtain ⟨state,diff,pde⟩ := sol x hx
  have eq := (equations κ s V x).mp pde
  have pos : 0 < V x none := safe (subset_closure state)
  exact ⟨pos,diff,eq,fluid hk pos (diff.differentiableAt (by simp)) eq⟩

end
end Cusp.Euler

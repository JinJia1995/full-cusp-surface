import CartesianCusp
import SobolevDensity
import CylinderData

/-!
# Cusp formation from distributional initial data

The initial perturbation is specified by its weak spatial derivatives.
The compact sets, comparison regions and smallness constants are chosen
before the perturbation. The same sequence of smooth solutions gives
the initial strong convergence, the limit solution and the lifespan.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph StripNorm
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : Normal.Symbols (Fin n) E}
  {S : Q (Fin n) E → LocalEnergy.Form E} {A : E → E →L[ℝ] E}
  {K W : Set (Q (Fin n) E)} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω : Set E}

set_option maxHeartbeats 6800000 in
theorem Problem.sobolev (p : Problem b S A K W f w x₀ Ω) :
    ∃ (ref : Reference b f w x₀ K) (win : ShapeWindow ref),
    ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    let lo : Point n := lower ref.r
    let up := upper ref.r period
    let ax := axes ref.width period hp
    let m := cylinderVolume ref.width period hp
    let t : Index n := none
    let a : Index n := some 0
    let y := fun i : Fin n => some i.succ
    let θ := time n
    let l := longitudinal n
    Reg.CauchyTheory ax b A Ω m (f ∘ l) → Reg.ContinuousDependence ax b A m (f ∘ l) Ω →
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ ref.r ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar-τ
    let Tmax := tstar+τ
    let c := ref.c
    let g₀ := f ∘ l
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ (k : ℕ) (L : ℝ) (pre aux : Reg.Region e t (Axes.origin e t) (spatial n) E k N L)
      (H : Set E), IsCompact H ∧ H ⊆ Ω ∧
      pre.lo 0 < P-D₀ ∧ P+D₀ < pre.up 0 ∧
      (∀ i, i ≠ 0 → pre.up i-pre.lo i = up i-lo i) ∧
      pre.Compatible a y b A ∧ aux.Compatible a y b A ∧
    ∃ ρ δ ξ₀ ε m₀ M₀ B Lp : ℝ,
    0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧ 0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B ∧ 0 < Lp ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
    ∀ (Z : List (Fin (n+1)) → Point n → E) (data : WeakPerturbation N period P D₀ Z),
    (∑ α ∈ words (Fin (n+1)) (N+1), ∫ x in supportCell period P D₀, ‖Z α x‖^2) ≤ (ξ*δ)^2 →
    let J := data.rows pre.lo pre.up f p.wave.smooth
    ∃ (T : ℝ) (V : Space n → E),
      T ∈ Ico (t₀+τ/2) Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧ |T-tstar| ≤ ξ/100 ∧
      (∀ j, Function.Periodic V (ax.period j)) ∧
      (∀ᵐ x ∂volume, V (spatial n x) = f (x 0) + Z [] x) ∧
      Reg.WeakCell e t N pre.lo pre.up (Axes.origin e t) (spatial n) 0 V J ∧
      (∀ x, θ x ∈ Ico 0 T → V x ∈ H) ∧
      (∀ x, θ x ∈ Ioo 0 T → ContDiffAt ℝ 1 V x ∧ Reg.PhysicalEquation e t a y b A V x) ∧
      (∀ x, θ x = 0 → D₀ ≤ |l x-P| → V x = g₀ x) ∧
      SingularPath ax V t₀ T (ε/2) m₀ M₀ B Lp ∧
      (∃ z : Icc lo up, ∃ q : ℝ, |q| ≤ B ∧ ∀ G : Space n → E,
        ContDiffAt ℝ 1 G (ax.labelLine T z q) →
        ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z q), θ x ∈ Ioo t₀ T → G x = V x)) ∧
      JetDevelopment ax pre aux m g₀ H c P D₀ J T V ∧
      (∀ (J' : List (Index n) → MeasureTheory.Lp E 2 (Cell.cellVolume pre.lo pre.up)) T' V',
        (⇑(J' []) =ᵐ[Cell.cellVolume pre.lo pre.up] fun z => f (z.val 0) + Z [] z.val) →
        JetDevelopment ax pre aux m g₀ H c P D₀ J' T' V' →
        T = T' ∧ ∀ x, θ x ∈ Ico 0 T → V x = V' x) ∧
      ∃ G : Set E, IsOpen G ∧ H ⊆ G ∧ G ⊆ Ω ∧
      ∃ (fᵢ : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (fᵢ i))
        (Tᵢ : ℕ → ℝ) (U F : ℕ → Space n → E),
        (∀ β ∈ Cell.spatialWords t (N+1), Tendsto (fun i =>
          Reg.smoothJet e pre.lo pre.up (Axes.origin e t) (spatial n) 0 (fᵢ i) (sm i) β) atTop (𝓝 (J β))) ∧
        (∀ i x, θ x = 0 → D₀ ≤ |l x-P| → fᵢ i x = g₀ x) ∧
        (∀ i j, Function.Periodic (fᵢ i) (ax.period j)) ∧
        (∀ i, Reg.mass e t N pre.lo pre.up (Axes.origin e t) (spatial n) (fᵢ i) g₀ 0 ≤ (ξ*δ)^2) ∧
        Tendsto Tᵢ atTop (𝓝 T) ∧
        (∀ i, Reg.Segment ax pre (fᵢ i) t₀ (U i) ∧
          Reg.Evolution ax aux b A G t₀ (Tᵢ i) Tmax (U i) (F i) ∧
          SmoothResult ax win S A N (F i) τ (Tᵢ i) ξ ρ) ∧
        Approximation ax aux m g₀ H c Tᵢ fᵢ (fun i => Reg.full θ t₀ (U i) (F i)) ∧
        LimitSolution ax aux m (limitField fᵢ) (fun i => Reg.full θ t₀ (U i) (F i)) T V := by
  obtain ⟨ref,win,run⟩ := p.finite_order
  refine ⟨ref,win,?_⟩
  intro period hp lo up ax m t a y θ l localTheory dependence
  obtain ⟨σ,hσ,hσr,small⟩ := run period hp localTheory dependence
  refine ⟨σ,hσ,hσr,?_⟩
  intro τ hτ tiny tstar t₀ Tmax c g₀
  obtain ⟨N₀,order⟩ := small τ hτ tiny
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨k,L,pre,aux,H,hH,inside,left,right,widths,geo,geo₂,
    ρ,δ,ξ₀,ε,m₀,M₀,B,Lp,hρ,hρc,hδ,hξ₀,hε,hm,hM,hB,hLp,solve⟩ := order N hN P D₀
  refine ⟨k,L,pre,aux,H,hH,inside,left,right,widths,geo,geo₂,
    ρ,δ,ξ₀,ε,m₀,M₀,B,Lp,hρ,hρc,hδ,hξ₀,hε,hm,hM,hB,hLp,?_⟩
  intro ξ hξ smallξ Z data bound J
  have jets := data.supported ref.width hp pre.lo pre.up f p.wave.smooth
  have trace := data.trace pre.lo pre.up f p.wave.smooth
  have periods (j : Fin n) : pre.up j.succ - pre.lo j.succ = period j := by
    simpa only [lower,upper,Fin.cases_succ,sub_zero] using widths j.succ (Fin.succ_ne_zero _)
  have mass := (data.cylinder_mass hp pre.lo pre.up periods left right f p.wave.smooth).le.trans bound
  obtain ⟨K',initial,⟨admissible,_⟩,T,V,life,err,precise,weak,stay,eqn,out,path,no,dev,unique,
    G,openG,cover,sub,fᵢ,sm,Tᵢ,U,F,conv,far,per,energy,lim,results,app,sol⟩ :=
    solve ξ hξ smallξ (J []) ⟨J,rfl,jets,mass⟩
  have le : pre.lo ≤ pre.up := fun i => (pre.chart.widths i).le
  have same := admissible.determined jets le initial
  have convJ : ∀ β ∈ Cell.spatialWords t (N+1), Tendsto (fun i =>
      Reg.smoothJet e pre.lo pre.up (Axes.origin e t) (spatial n) 0 (fᵢ i) (sm i) β)
      atTop (𝓝 (J β)) := by
    intro β hβ
    have eq : K' β = J β := same β hβ
    rw [← eq]
    exact conv β hβ
  have atZero : ⇑(J []) =ᵐ[Cell.cellVolume pre.lo pre.up] fun z =>
      V (Reg.liftCell pre.lo pre.up (Axes.origin e t) (spatial n) 0 z) := by
    rw [← initial]
    exact weak.1
  have onCell : ∀ᵐ x ∂Cell.cellVolume pre.lo pre.up,
      V (spatial n x.val) = f (x.val 0) + Z [] x.val := by
    simpa only [Reg.liftCell,Axes.origin,zero_smul,zero_add] using atZero.symm.trans trace
  refine ⟨T,V,life,err,precise,sol.per,?_,⟨atZero,?_⟩,stay,eqn,out,path,no,?_,?_,
    G,openG,cover,sub,fᵢ,sm,Tᵢ,U,F,convJ,far,per,energy,lim,results,app,sol⟩
  · exact data.cylinder_trace hp pre.lo pre.up periods left right f V
      (fun j => by simpa only [axes_period] using sol.per j) out onCell
  · exact Reg.weak_rows_of_jets e t N pre.lo pre.up (Axes.origin e t) (spatial n) 0
      fᵢ sm J convJ le
  · obtain ⟨u,hu,supp,periodic,old,tail⟩ := dev
    refine ⟨u,hu,supp,periodic,?_,tail⟩
    intro β hβ
    have eq : K' β = J β := same β hβ
    rw [← eq]
    exact old β hβ
  · intro J' T' V' eq other
    exact unique J' T' V' (MeasureTheory.Lp.ext (eq.trans trace.symm)) other

end
end Cusp.Cartesian

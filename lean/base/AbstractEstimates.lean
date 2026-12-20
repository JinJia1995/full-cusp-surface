import AbstractCusp
import CartesianNorm

/-!
# The physical solution and its graph estimates

First choose the cell and the constants. Every perturbation in this
ball has a maximal smooth development. Its lifespan differs from the
plane time by at most a fixed constant times the spatial norm.
-/
namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

theorem data_radius {δ ξ₀ : ℝ} (hd : 0 < δ) (hx : 0 < ξ₀) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ e : ℝ, Real.sqrt e ≤ η →
      ∃ ξ : ℝ, 0 ≤ ξ ∧ ξ ≤ ξ₀ ∧ e ≤ (ξ*δ)^2 ∧ ξ/100 = C*Real.sqrt e := by
  refine ⟨ξ₀*δ,1/(100*δ),mul_pos hx hd,by positivity,?_⟩
  intro e he
  refine ⟨Real.sqrt e/δ,div_nonneg (Real.sqrt_nonneg _) hd.le,(div_le_iff₀ hd).mpr he,?_,by ring⟩
  rw [div_mul_cancel₀ _ hd.ne']
  rcases le_total 0 e with pos | neg
  · exact (Real.sq_sqrt pos).ge
  · exact neg.trans (sq_nonneg _)

set_option maxHeartbeats 3600000 in
theorem Symmetric.estimates (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) (hd : 2 ≤ n+1) :
    ∃ (b₀ : Normal.Symbols (Fin n) E) (K : Set (Frame.Q (Fin n) E))
      (ref : Reference b₀ f w x₀ K) (win : ShapeWindow ref), b₀.D = D ∧
    ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    let hr := ref.width
    localTheory hr period hp A D Ω f →
    ∃ σ : ℝ, 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let T₀ := Plane.T w x₀
    let s := T₀-τ
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ a b : Point n, a 0 < P-D₀ ∧ P+D₀ < b 0 ∧
      (∀ i : Fin n, b i.succ-a i.succ = period i) ∧
    ∃ ρ η C ε m M H Lp : ℝ, 0 < ρ ∧ ρ ≤ ref.c/50 ∧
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
      TerminalCusp hr period hp U s T ε m M H Lp ∧
      ∃ F : Space n → E, (∀ x, time n x ∈ Ioo 0 T → U =ᶠ[𝓝 x] F) ∧
        SmoothResult (axes hr period hp) win (fun z => B z.1) A N F τ T (100*(C*size)) ρ := by
  obtain ⟨b,dir,K,W,⟨problem⟩⟩ := sys.assemble prof hd
  subst D
  obtain ⟨ref,win,run⟩ := problem.smooth
  refine ⟨b,K,ref,win,rfl,?_⟩
  intro period hp hr lc
  obtain ⟨σ,hσ,hs,short⟩ := run period hp (localTheory.apply (b := b) lc)
  refine ⟨σ,hσ,hs.trans_lt ref.time,?_⟩
  intro τ hτ small T₀ s
  obtain ⟨N₀,choose⟩ := short τ hτ small
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨a,a',left,right,width,ρ,δ,ξ₀,ε,m,M,H,Lp,hρ,hρc,hδ,hξ,hε,hm,hM,hH,hL,solve⟩ :=
    choose N hN P D₀
  obtain ⟨η,C,hη,hC,radius⟩ := data_radius hδ hξ
  refine ⟨a,a',left,right,?_,ρ,η,C,ε,m,M,H,Lp,hρ,hρc,hη,hC,hε,hm,hM,hH,hL,?_⟩
  · intro i
    simpa only [lower,upper,Fin.cases_succ,sub_zero] using width i.succ (Fin.succ_ne_zero _)
  intro h reg tail per size bound
  obtain ⟨ξ,hn,hx,mass,err⟩ := radius _ bound
  let g := (f ∘ Cartesian.longitudinal n) + lift h
  have smooth : ContDiff ℝ ∞ g := (prof.smooth.comp (Cartesian.longitudinal n).contDiff).add (lift_smooth reg)
  have outside (x : Space n) (_ : time n x = 0) (far : D₀ ≤ |Cartesian.longitudinal n x-P|) :
      g x = (f ∘ Cartesian.longitudinal n) x := by
    have zero : lift h x = 0 := tail (spaceProj n x) far
    simp only [g,Pi.add_apply,zero,add_zero]
  have periodic (i : Fin n) : Function.Periodic g ((axes ref.width period hp).period i) := by
    intro x
    simp only [g,Pi.add_apply,Function.comp_apply,map_add,
      ((axes ref.width period hp).common_period i).2,add_zero,lift_transverse ref.width hp per i x]
  rw [← initial_mass N a a' f h prof.smooth reg] at mass
  obtain ⟨T,U,life,_,error,trace,periods,sol,maximality,path,_,F,agree,graph⟩ :=
    solve ξ hn hx g smooth outside periodic mass
  have late := (lt_add_of_pos_right s (half_pos hτ)).trans_le life.1
  refine ⟨T,U,life,error.trans_eq err,fun z => trace _ (spatial_none z),?_,sol,
    physical_maximal maximality,terminal_cusp path late hε hm,F,agree,?_⟩
  · intro i
    rw [← axes_period ref.width period hp]
    exact periods i
  have scale : 100*(C*size) = ξ := by
    change 100*(C*Real.sqrt (initialMass N a a' h)) = ξ
    rw [← err]
    ring
  rw [scale]
  exact graph

end
end Cusp.Branch

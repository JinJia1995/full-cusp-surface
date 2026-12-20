import TerminalExteriorMaximal
import MaximalCusp
import InitialCompletion
import EarlyBackground
import PrefixRigidity

/-!
# Convergence of the joined solutions before the first singularity

The initial cell gives the Cauchy estimate at time zero. We join the
early and late solutions and use their uniform slice bounds at each
positive distance from the terminal time. Convergence on closed time
intervals below this time gives a classical limit and a singular path.
-/
namespace Cusp.StripNorm
open Filter MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {K W : Set (Q ι E)}
  {n : ℕ} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

variable [CompleteSpace D]

set_option maxHeartbeats 24000000 in
theorem prefix_cylinder_keep_exterior
    (wave : Datum b A f w x₀)
    (tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0)
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y)
    (laws : SymbolLaws b S A K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (pos : ∀ z ∈ K, ∀ v, v ≠ 0 → 0 < S z v v)
    (symm : ∀ z ∈ K, ∀ v w, S z v w = S z w v)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hd : 2 ≤ n+1) (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (room : (f x₀, (0,0), 0, 0) ∈ interior K) :
    ∃ (α : ℝ) (ref : Reference b f w x₀ K) (win : ShapeWindow ref) (L₀ : ℝ),
    0 < α ∧ (∀ q, α * deriv w q ≤ 1) ∧ 0 < L₀ ∧
    ∀ ν : ℝ, 0 ≤ ν →
    ∀ {lo up : Point n} (ax : Axes e t a y θ l lo up ref.r),
    (∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w) →
    ∃ d σ : ℝ, 0 < d ∧ 0 < σ ∧ σ ≤ ref.r ∧
    let center := ref.track (Plane.T w x₀) 0
    let cut := Reg.restartCut l center d
    ∃ Z : D → E, ContDiff ℝ ∞ Z ∧ (∀ i, Function.Periodic Z (ax.period i)) ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar - τ
    let Tmax := tstar + τ
    let C := ref.corridor
    let c := ref.c
    let U₀ := f x₀
    let g₀ := f ∘ l
    let v₁ := f ∘ preLabel w x₀ α t₀ θ l
    let g₂ := Reg.modify cut U₀ v₁
    (∀ x, θ x = t₀ → g₂ x = Z x) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {k : ℕ} (L : ℝ), L₀ ≤ L →
    ∀ (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
      (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k),
    pre.start = 0 → pre.stop = t₀ → aux.start = t₀ → aux.stop = Tmax →
    first.d.left t₀ ≤ aux.lo → aux.up ≤ first.d.right t₀ →
    (∀ i, i ≠ ax.k → pre.up i-pre.lo i = up i-lo i) →
    (∀ i, i ≠ ax.k → aux.up i-aux.lo i = up i-lo i) →
    ∀ P D₀ : ℝ, aux.lo ax.k < P-(D₀+ν*pre.stop) → P+(D₀+ν*pre.stop) < aux.up ax.k →
    Reg.Geometry ax pre b A ν → Reg.Geometry ax aux b A ν →
    pre.dir = aux.dir → pre.C = aux.C →
    (∀ q, Metric.closedBall (f q) pre.gap ⊆ pre.sys.W) →
    Reg.BoxContains ax first t₀ (C.m t₀) (C.M t₀) →
    Reg.BoxContains ax second t₀ (C.m t₀) (C.M t₀) →
    Reg.BoxContains ax second Tmax (C.m Tmax) (C.M Tmax) →
    ∀ (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m] (Ω outer : Set E),
    IsCompact outer → (Prod.fst '' K ∪ outer ⊆ Ω) → pre.sys.W ⊆ Ω →
    (∀ u ∈ outer, Metric.closedBall u aux.gap ⊆ aux.sys.W) →
    Reg.LocalTheory ax aux b A Ω m g₀ → Reg.NeighborSolve ax aux Z outer m g₀ →
    PrefixConvergence ax aux m g₀ Ω →
    ∀ η : ℝ, 0 < η → Reg.EarlySolve ax pre v₁ η P D₀ ν →
    ∃ ρ δ ξ₀ ε m₀ M₀ B Lp : ℝ,
    0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧ 0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B ∧ 0 < Lp ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
    ∀ fᵢ : ℕ → D → E, (∀ i, ContDiff ℝ ∞ (fᵢ i)) →
    (∀ i x, θ x = 0 → D₀ ≤ |l x-P| → fᵢ i x = g₀ x) →
    (∀ i j, Function.Periodic (fᵢ i) (ax.period j)) →
    (∀ i, Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L (fᵢ i) g₀ 0 ≤ (ξ*δ)^2) →
    (∀ ζ : ℝ, 0 < ζ → ∃ h : ℕ, ∀ i ≥ h, ∀ j ≥ h,
      Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L (fᵢ i) (fᵢ j) 0 ≤ ζ) →
    ∃ (Tᵢ : ℕ → ℝ) (U F : ℕ → D → E) (T : ℝ) (V : D → E),
      let Y := fun i => Reg.full θ t₀ (U i) (F i)
      (∀ i, Reg.Segment ax pre (fᵢ i) t₀ (U i) ∧
        Reg.Evolution ax aux b A Ω t₀ (Tᵢ i) Tmax (U i) (F i) ∧
        SmoothResult ax win S A N (F i) τ (Tᵢ i) ξ ρ) ∧
      (∀ x, θ x = 0 → Tendsto (fun i => fᵢ i x) atTop (𝓝 (limitField fᵢ x))) ∧
      T ∈ Ico (t₀+τ/2) Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧ Tendsto Tᵢ atTop (𝓝 T) ∧
      PastApproximation ax aux m g₀ (pre.sys.W ∪ (Prod.fst '' K ∪ outer)) c Tᵢ fᵢ Y ∧
      ClassicalLimit ax aux m (limitField fᵢ) Y T V ∧
      SingularPath ax V t₀ T (ε/2) m₀ M₀ B Lp ∧
      (∃ (Dext : ℝ) (Yext : ℕ → D → E),
        (∀ v ∈ Icc t₀ Tmax, ref.track v (-(ref.r/4)) ≤ ref.track tstar 0-3*d ∧
          ref.track tstar 0+3*d ≤ ref.track v (ref.r/4)) ∧
        ξ ≤ win.tol ∧ ξ*(c/100) ≤ d/2 ∧
        (∀ i, ContDiff ℝ ∞ (Yext i)) ∧
        (∀ i j, Function.Periodic (Yext i) (ax.period j)) ∧
        (∀ i v, v ∈ Icc t₀ Tmax → SliceBound ax m g₀ outer (Yext i) v Dext) ∧
        (∀ i x, θ x ∈ Ico t₀ (Tᵢ i) → 2*d < |l x-center| →
          F i =ᶠ[𝓝 x] Yext i)) ∧
      ∃ z : Icc lo up, ∃ q : ℝ, |q| ≤ B ∧ ∀ G : D → E,
        ContDiffAt ℝ 1 G (ax.labelLine T z q) →
        ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z q), θ x ∈ Ioo t₀ T → G x = V x) := by
  classical
  obtain ⟨α,ref,win,L₀,ha,upper,hL₀,chooseAxis⟩ :=
    maximal_cusp_keep_exterior (e := e) (t := t) (a := a) (y := y) (θ := θ) (l := l)
      wave tail laws hs pos symm hnorm hd p hv hadj room
  refine ⟨α,ref,win,L₀,ha,upper,hL₀,?_⟩
  intro ν hν lo up ax span
  obtain ⟨d,σ,hD,hσ,size,selectTime⟩ := chooseAxis ν hν ax span
  refine ⟨d,σ,hD,hσ,size,?_⟩
  intro center cut
  obtain ⟨Z,sZ,pZ,step⟩ := selectTime
  refine ⟨Z,sZ,pZ,?_⟩
  intro τ hτ short tstar t₀ Tmax C c U₀ g₀ v₁ g₂
  obtain ⟨agree,N₀,selectOrder⟩ := step τ hτ short
  refine ⟨agree,max N₀ (2*sob (n+1)+1 + sob (n+1)),?_⟩
  intro N hN k L hL pre aux first second start stop restart finish left right widths widths₂
    P D₀ left₀ right₀ geo geo₂ eqns eqC margin entrance boxStart boxFinish
    m inst Ω outer compact safe sub buffer lc near stable η hη localSolve
  letI := FiniteDimensional.complete ℝ E
  have hg : ContDiff ℝ ∞ g₀ := wave.smooth.comp l.contDiff
  have hc : 0 < c := ref.positive
  have before : τ < tstar := (short.trans size).trans_lt ref.time
  have ht : 0 < t₀ := sub_pos.mpr before
  have time : t₀ ∈ Ico 0 tstar := ⟨ht.le,sub_lt_self _ hτ⟩
  obtain ⟨order,embed⟩ := max_le_iff.mp hN
  obtain ⟨ρ,δ,ξ₁,ε,m₀,M₀,B,Lp,budget,Dext,hρ,hρc,hδ,hξ₁,hε,hm,hM,hB,hLp,sep,run⟩ :=
    selectOrder N order L hL pre aux first second start stop restart finish left right
      widths widths₂ P D₀ left₀ right₀ geo geo₂ eqns eqC margin entrance boxStart boxFinish
      m g₀ Ω outer hg compact safe sub buffer lc near η hη localSolve
  obtain ⟨lower,upper₁⟩ := first.d.outer (pre.times.trans_eq stop)
  have hl := ((lower.trans left) ax.k).trans_lt left₀
  have hr := right₀.trans_le ((right.trans upper₁) ax.k)
  have add := le_add_of_nonneg_right (a := D₀) (mul_nonneg hν (ht.le.trans_eq stop.symm))
  have h₁ := hl.trans_le (sub_le_sub_left add P)
  have h₂ := (add_le_add le_rfl add).trans_lt hr
  have range (q) := margin q (Metric.mem_closedBall_self pre.pos.le)
  obtain ⟨pad,hpad,old,init⟩ := geo.pre_tube wave ha upper time range
  have refSeg : Reg.Segment ax pre g₀ pre.stop v₁ := by
    rw [stop]
    exact ⟨⟨pad,hpad,old⟩,init⟩
  obtain ⟨A₀,finite,total⟩ := Reg.early_background ax m wave ha upper time stationary
  obtain ⟨B₁,firstBound⟩ := geo.early_energy refSeg widths hl hr embed hη m g₀ hg A₀
    (by rw [stop]; exact finite) (by rw [stop]; exact total)
  refine ⟨ρ,δ,min ξ₁ τ,ε,m₀,M₀,B,Lp,hρ,hρc,hδ,lt_min hξ₁ hτ,hε,hm,hM,hB,hLp,?_⟩
  intro ξ hx hξ fᵢ smooth outside periodic mass cauchy
  obtain ⟨tiny,hτξ⟩ := le_min_iff.mp hξ
  obtain ⟨initial,trace⟩ := geo.initial_completion widths h₁ h₂ embed m smooth periodic outside cauchy
  choose Tᵢ U F results using fun i =>
    run ξ hx tiny (fᵢ i) (smooth i) (outside i) (periodic i) (mass i)
  have seg (i) := (results i).1
  have ev (i) := (results i).2.1
  have early (i) := (results i).2.2.1
  have main (i) := (results i).2.2.2.1
  have info (i) := (results i).2.2.2.2
  have firstEnergy (i) : ∀ v ∈ Icc 0 t₀, SliceBound ax m g₀ pre.sys.W (U i) v B₁ := by
    have step := firstBound (outside i) (show Reg.Segment ax pre (fᵢ i) pre.stop (U i) from
      stop.symm ▸ seg i) (early i)
    rwa [stop] at step
  obtain ⟨app,paths⟩ := past_family seg ev eqns eqC sub lc.inside
    (fun i => (info i).2.2.1) firstEnergy (budget := budget) (fun i => (info i).2.2.2.1)
  have small : ξ*(ρ/2)/c ≤ τ/2 := by
    rw [div_le_iff₀ hc]
    apply (mul_le_mul_of_nonneg_left (show ρ/2 ≤ c/2 by linarith only [hρc,hc]) hx).trans
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hτξ hc.le) (by norm_num)
  have all := pre.sys.compact.union ((p.compact.image continuous_fst).union compact)
  obtain ⟨T,V,time',err,lim,solution,path,no⟩ := app.physical_limit stable all
    (union_subset sub safe) hc smooth initial trace ht (half_pos hτ) hε hm hM
    (fun i => (info i).1) (fun i => (info i).2.1) paths
  have last : T < Tmax := by
    have near : T - tstar ≤ τ/2 := (le_abs_self _).trans (err.trans small)
    dsimp only [Tmax]
    linarith only [near,hτ]
  choose Yext hy hper hslab hfar using fun i => (info i).2.2.2.2.2.2
  exact ⟨Tᵢ,U,F,T,V,fun i => ⟨seg i,ev i,main i⟩,trace,⟨time'.1,last⟩,err,lim,app,solution,path,
    ⟨Dext,Yext,sep,(info 0).2.2.2.2.1,(info 0).2.2.2.2.2.1,hy,hper,hslab,hfar⟩,no⟩

end
end Cusp.StripNorm

#print axioms Cusp.StripNorm.prefix_cylinder_keep_exterior

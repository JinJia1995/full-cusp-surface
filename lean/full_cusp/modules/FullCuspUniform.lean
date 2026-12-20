import TerminalExteriorHandoff

/-!
# Uniform exterior estimates before choosing the perturbation

We follow the proofs of `prefix_cylinder_keep_exterior` and
`prefix_cusp_keep_graphs_exterior` in the terminal atlas. The original
existentials forget at what stage the restart radius, shape window and
exterior bound were chosen. Here that order matters. In particular the
same exterior bound must work for every auxiliary clock.

The local evolutions and all compactness and convergence estimates
below are those of the original construction.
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
theorem prefix_cylinder_uniform_exterior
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
    ∃ ρ δ ξ₀ ε m₀ M₀ B Lp Dext : ℝ,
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
      (∃ (Yext : ℕ → D → E),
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
  refine ⟨ρ,δ,min ξ₁ τ,ε,m₀,M₀,B,Lp,Dext,hρ,hρc,hδ,lt_min hξ₁ hτ,hε,hm,hM,hB,hLp,?_⟩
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
    ⟨Yext,sep,(info 0).2.2.2.2.1,(info 0).2.2.2.2.2.1,hy,hper,hslab,hfar⟩,no⟩

set_option maxHeartbeats 32000000 in
theorem prefix_cusp_uniform_exterior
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
    (room : (f x₀, (0,0), 0, 0) ∈ interior K)
    (Ω : Set E) (ho : IsOpen Ω) (proj : Prod.fst '' K ⊆ Ω)
    (inside : ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, f x₀ + u • (f q - f x₀) ∈ Ω)
    (B₀ : E → LocalEnergy.Form E) (hB₀ : ∀ z ∈ Ω, ContDiffAt ℝ 1 B₀ z)
    (pos₀ : ∀ z ∈ Ω, ∀ v, v ≠ 0 → 0 < B₀ z v v)
    (sym₀ : ∀ z ∈ Ω, ∀ v w, B₀ z v w = B₀ z w v)
    (hA : ∀ z ∈ Ω, ContDiffAt ℝ ∞ A z)
    (hD : ∀ i, ∀ z ∈ Ω, ContDiffAt ℝ ∞ (b.D i) z)
    (adjA : ∀ z ∈ Ω, ∀ v w, B₀ z (A z v) w = B₀ z v (A z w))
    (adjD : ∀ i, ∀ z ∈ Ω, ∀ v w, B₀ z (b.D i z v) w = B₀ z v (b.D i z w)) :
    ∃ (ref : Reference b f w x₀ K) (win : ShapeWindow ref),
    ∀ {lo up : Point n} (ax : Axes e t a y θ l lo up ref.r),
    Function.Injective ax.j → (∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w) →
    ∀ (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m],
    (∀ X : Set E, IsCompact X → X ⊆ Ω → Reg.CauchyTheory ax b A (interior X) m (f ∘ l)) →
    (∀ {k N : ℕ} {L : ℝ} {aux : Reg.Region e t (Axes.origin e t) ax.L E k N L}
      {G : Set E}, G ⊆ Ω → aux.Compatible a y b A → PrefixConvergence ax aux m (f ∘ l) G) →
    ∃ (d σ : ℝ) (outer X : Set E), 0 < d ∧ IsCompact outer ∧ outer ⊆ Ω ∧
    IsCompact X ∧ X ⊆ Ω ∧ 0 < σ ∧ σ ≤ ref.r ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar-τ
    let Tmax := tstar+τ
    let c := ref.c
    let g₀ := f ∘ l
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ (k : ℕ) (L : ℝ) (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N L)
      (H : Set E), IsCompact H ∧ H ⊆ X ∧
      pre.lo ax.k < P-D₀ ∧ P+D₀ < pre.up ax.k ∧
      (∀ i, i ≠ ax.k → pre.up i-pre.lo i = up i-lo i) ∧
      pre.Compatible a y b A ∧ aux.Compatible a y b A ∧
    ∃ ρ δ ξ₀ ε m₀ M₀ B Lp Dext : ℝ,
    0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧ 0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B ∧ 0 < Lp ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
    ∀ J : List κ → MeasureTheory.Lp E 2 (Cell.cellVolume pre.lo pre.up),
    SupportedJets ax N pre.lo pre.up P D₀ g₀ J →
    (∑ β ∈ Cell.spatialWords t (N+1), ‖J β -
      Reg.smoothJet e pre.lo pre.up (Axes.origin e t) ax.L 0 g₀
        (wave.smooth.comp l.contDiff) β‖^2) ≤ (ξ*δ)^2 →
    ∃ (T : ℝ) (V : D → E),
      T ∈ Ico (t₀+τ/2) Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧ |T-tstar| ≤ ξ/100 ∧
      Reg.WeakCell e t N pre.lo pre.up (Axes.origin e t) ax.L 0 V J ∧
      (∀ x, θ x ∈ Ico 0 T → V x ∈ H) ∧
      (∀ x, θ x ∈ Ioo 0 T → ContDiffAt ℝ 1 V x ∧ Reg.PhysicalEquation e t a y b A V x) ∧
      (∀ x, θ x = 0 → D₀ ≤ |l x-P| → V x = g₀ x) ∧
      SingularPath ax V t₀ T (ε/2) m₀ M₀ B Lp ∧
      ClassicalDevelopment ax pre aux m g₀ H c P D₀ J T V ∧
      (∀ x, θ x ∈ Ico 0 T → ContinuousWithinAt V {y | 0 ≤ θ y} x) ∧
      (∃ (Tᵢ : ℕ → ℝ) (U F fᵢ : ℕ → D → E),
        Tendsto Tᵢ atTop (𝓝 T) ∧
        (∀ i, SmoothResult ax win S A N (F i) τ (Tᵢ i) ξ ρ) ∧
        PastApproximation ax aux m g₀ H c Tᵢ fᵢ (fun i => Reg.full θ t₀ (U i) (F i)) ∧
        ClassicalLimit ax aux m (limitField fᵢ) (fun i => Reg.full θ t₀ (U i) (F i)) T V ∧
        0 < t₀ ∧ (∀ i, t₀ < Tᵢ i) ∧
        (∀ x, θ x ∈ Ioo 0 T → LocalJets (fun i => Reg.full θ t₀ (U i) (F i)) x) ∧
        (∃ (Yext : ℕ → D → E),
          0 < d ∧
          (∀ v ∈ Icc t₀ Tmax, ref.track v (-(ref.r/4)) ≤ ref.track tstar 0-3*d ∧
          ref.track tstar 0+3*d ≤ ref.track v (ref.r/4)) ∧
        ξ ≤ win.tol ∧ ξ*(c/100) ≤ d/2 ∧
        (∀ i, ContDiff ℝ ∞ (Yext i)) ∧
          (∀ i j, Function.Periodic (Yext i) (ax.period j)) ∧
          (∀ i v, v ∈ Icc t₀ Tmax → SliceBound ax m g₀ outer (Yext i) v Dext) ∧
          (∀ i x, θ x ∈ Ico t₀ (Tᵢ i) → 2*d < |l x-ref.track tstar 0| →
            F i =ᶠ[𝓝 x] Yext i))) ∧
      (∀ J' T' V', J' [] = J [] → ClassicalDevelopment ax pre aux m g₀ H c P D₀ J' T' V' →
        T = T' ∧ ∀ x, θ x ∈ Ico 0 T → V x = V' x) := by
  classical
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨α,ref,win,L₀,ha,upper,_,chooseAxis⟩ :=
    prefix_cylinder_uniform_exterior (e := e) (t := t) (a := a) (y := y) (θ := θ) (l := l)
      wave tail stationary laws hs pos symm hnorm hd p hv hadj room
  refine ⟨ref,win,?_⟩
  intro lo up ax inj span m inst lc dep
  obtain ⟨X,hX,sub,project,segments⟩ := Reg.compact_states ho (p.compact.image continuous_fst)
    proj wave.smooth.continuous stationary inside
  let G := interior X
  have small := lc X hX sub
  obtain ⟨dir,C,F₀,normal,law,sys,eqX⟩ := Reg.physical_system ax inj b A X B₀ hX
    (fun z hz => hB₀ z (sub hz)) (fun z hz => pos₀ z (sub hz)) (fun z hz => sym₀ z (sub hz))
    (fun z hz => hA z (sub hz)) (fun i z hz => hD i z (sub hz))
    (fun z hz => adjA z (sub hz)) (fun i z hz => adjD i z (sub hz))
  have domain : G ⊆ sys.W := by rw [eqX]; exact interior_subset
  obtain ⟨ν,hν,speed⟩ := sys.speed_exists ax.k
  obtain ⟨d,σ,hd',hσ,size,selectTime⟩ := chooseAxis ν hν.le ax span
  obtain ⟨Z,sZ,pZ,step⟩ := selectTime
  obtain ⟨σ',pos',le,outer,compact,safe,near⟩ :=
    Reg.uniform_restart (ref := ref) (ν := ν) ax small isOpen_interior wave ha upper stationary
      segments hd' hσ size sZ pZ (fun τ hτ short => (step τ hτ short).1)
  refine ⟨d,σ',outer,X,hd',compact,safe.trans (interior_subset.trans sub),hX,sub,
    pos',le.trans size,?_⟩
  intro τ hτ tiny tstar t₀ Tmax c g₀
  have short := tiny.trans le
  have ht : 0 < t₀ := sub_pos.mpr ((short.trans size).trans_lt ref.time)
  have time : t₀ ∈ Ico 0 tstar := ⟨ht.le,sub_lt_self _ hτ⟩
  have finishTime : t₀ ≤ Tmax := (sub_le_self _ hτ.le).trans (le_add_of_nonneg_right hτ.le)
  obtain ⟨_,N₀,chooseOrder⟩ := step τ hτ short
  refine ⟨max N₀ (2*sob (n+1)+1 + sob (n+1)),?_⟩
  intro N order P D₀
  obtain ⟨large,hN⟩ := max_le_iff.mp order
  let L := max L₀ sys.L
  let corridor := ref.corridor
  obtain ⟨k,pre,aux,first,second,start,stop,restart,finish,left,right,widths,widths₂,
    left₀,right₀,geo,geo₂,eqns,eqC,margin,entrance,boxStart,boxFinish,states,domain₂,buffer⟩ :=
    Reg.physical_boxes ax span dir normal law sys (L := L) (le_max_right _ _) hν.le speed
      isOpen_interior domain wave.smooth.continuous stationary segments compact safe hN ht.le
      finishTime (corridor.m t₀) (corridor.M t₀) (corridor.m Tmax) (corridor.M Tmax) P D₀
  obtain ⟨lower,upper₁⟩ := first.d.outer (pre.times.trans_eq stop)
  have hl := ((lower.trans left) ax.k).trans_lt left₀
  have hr := right₀.trans_le ((right.trans upper₁) ax.k)
  have add := le_add_of_nonneg_right (a := D₀) (mul_nonneg hν.le (ht.le.trans_eq stop.symm))
  have h₁ := hl.trans_le (sub_le_sub_left add P)
  have h₂ := (add_le_add le_rfl add).trans_lt hr
  have run := near τ hτ tiny aux restart finish widths₂ hN geo₂ domain₂
  have stable := dep (show G ⊆ Ω from interior_subset.trans sub) geo₂.law
  obtain ⟨η,hη,before⟩ := geo.solve_before small states wave ha upper stationary time stop
    widths hN hl hr margin
  have both := union_subset project safe
  obtain ⟨ρ,δ,ξ₀,ε,m₀,M₀,B,Lp,Dext,hρ,hρc,hδ,hξ₀,hε,hm,hM,hB,hLp,solve⟩ :=
    chooseOrder N large L (le_max_left _ _) pre aux first second start stop restart finish
      left right widths widths₂ P D₀ left₀ right₀ geo geo₂ eqns eqC margin entrance boxStart boxFinish
      m G outer compact both states buffer (small.local_theory isOpen_interior geo₂ domain₂)
      run stable η hη before
  let H := pre.sys.W ∪ (Prod.fst '' K ∪ outer)
  have hH : IsCompact H := pre.sys.compact.union ((p.compact.image continuous_fst).union compact)
  have cover : H ⊆ G := union_subset states both
  refine ⟨k,L,pre,aux,H,hH,cover.trans interior_subset,h₁,h₂,widths,geo.law,geo₂.law,
    ρ,δ,ξ₀,ε,m₀,M₀,B,Lp,Dext,hρ,hρc,hδ,hξ₀,hε,hm,hM,hB,hLp,?_⟩
  intro ξ hx hξ J data bound
  have hg : ContDiff ℝ ∞ g₀ := wave.smooth.comp l.contDiff
  have pg (i) : Function.Periodic g₀ (ax.period i) := by
    intro x
    simp only [g₀,Function.comp_apply,map_add,(ax.common_period i).2,add_zero]
  obtain ⟨u,hu,out,per,mass,jets⟩ := data.closed_ball hg pg (mul_nonneg hx hδ.le) bound
  have cau := Reg.mass_cauchy_of_jets e t N pre.lo pre.up (Axes.origin e t) ax.L 0 u hu J jets
  obtain ⟨Tᵢ,U,F,T,V,runs,trace,life,err,lim,app,sol,path,⟨Yext,hsep,htol,hclose,hy,hper,hslab,hfar⟩,_⟩ :=
    solve ξ hx hξ u hu out per mass cau
  have hc : 0 < c := ref.positive
  have precise : |T-tstar| ≤ ξ/100 := by
    apply err.trans
    rw [div_le_iff₀ hc]
    have := mul_le_mul_of_nonneg_left hρc hx
    linarith only [this]
  have point (x : D) (hx : θ x = 0) : Tendsto (fun i => u i x) atTop (𝓝 (V x)) := by
    rw [sol.trace x hx]
    exact trace x hx
  have weak := Reg.weak_cell_of_jets e t N pre.lo pre.up (Axes.origin e t) ax.L 0 u hu J jets V
    (fun z => point _ (by simp [Reg.liftCell,Axes.origin,ax.horizontal]))
    (fun i => (pre.chart.widths i).le)
  have existsSol : ClassicalDevelopment ax pre aux m g₀ H c P D₀ J T V :=
    ⟨u,hu,out,per,jets,Tᵢ,_,lim,app,sol,t₀,ε/2,m₀,M₀,B,Lp,ht,
      (lt_add_of_pos_right _ (half_pos hτ)).trans_le life.1,path⟩
  refine ⟨T,V,life,err,precise,weak,sol.stays app span hH hc lim,
    ?_,?_,path,existsSol,sol.continuous,
    ⟨Tᵢ,U,F,u,lim,fun i => (runs i).2.2,app,sol,ht,fun i => (runs i).2.1.positive,?_,Yext,hd',hsep,htol,hclose,hy,hper,hslab,hfar⟩,?_⟩
  · intro x hx
    exact ⟨sol.regular x hx,(geo₂.law.equation (sol.phys x hx).2).self_of_nhds⟩
  · intro x hx far
    exact tendsto_nhds_unique (point x hx) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (out i x hx far).symm))
  · intro x hx
    have dep := stable H hH cover app hc (fun v hv => lim.eventually (lt_mem_nhds hv)) sol.initial
    exact (dep (θ x) ⟨hx.1.le,hx.2⟩).2 hx.1 x rfl
  · intro J' T' V' same other
    exact ClassicalDevelopment.unique geo widths h₁ h₂ hN stable hH cover hc
      same.symm existsSol other

end
end Cusp.StripNorm

#print axioms Cusp.StripNorm.prefix_cusp_uniform_exterior


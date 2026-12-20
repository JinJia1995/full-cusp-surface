import TerminalExteriorComparison
import ComparisonCusp
import LiftRegion
import FixedRestart
import NeighborTrace

/-!
# Cusp formation from smooth initial traces

Use the auxiliary local solver also at its central datum. This gives
a reference on the same time interval and in the same compact state
set. The two smooth reference fields on the finite cells determine a
common derivative bound. Thus no high derivative controls the choice
of the length of the comparison interval.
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
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

variable [CompleteSpace D]

set_option maxHeartbeats 24000000 in
theorem maximal_cusp_keep_exterior
    (wave : Datum b A f w x₀)
    (tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0)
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
    ∀ (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m] (base : D → E) (Ω outer : Set E),
    ContDiff ℝ ∞ base → IsCompact outer → (Prod.fst '' K ∪ outer ⊆ Ω) → pre.sys.W ⊆ Ω →
    (∀ u ∈ outer, Metric.closedBall u aux.gap ⊆ aux.sys.W) →
    Reg.LocalTheory ax aux b A Ω m base → Reg.NeighborSolve ax aux Z outer m base →
    ∀ η : ℝ, 0 < η → Reg.EarlySolve ax pre v₁ η P D₀ ν →
    ∃ (ρ δ ξ₀ ε m₀ M₀ B Lp : ℝ) (budget : ℝ → ℝ) (Dext : ℝ),
    0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧ 0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B ∧ 0 < Lp ∧
    (∀ v ∈ Icc t₀ Tmax, ref.track v (-(ref.r/4)) ≤ center-3*d ∧
      center+3*d ≤ ref.track v (ref.r/4)) ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
    ∀ f₀ : D → E, ContDiff ℝ ∞ f₀ →
    (∀ x, θ x = 0 → D₀ ≤ |l x-P| → f₀ x = g₀ x) →
    (∀ i, Function.Periodic f₀ (ax.period i)) →
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L f₀ g₀ 0 ≤ (ξ*δ)^2 →
    ∃ T U field, Reg.Segment ax pre f₀ t₀ U ∧ Reg.Evolution ax aux b A Ω t₀ T Tmax U field ∧
      EarlyControl ax pre U v₁ η ∧ SmoothResult ax win S A N field τ T ξ ρ ∧
      T ∈ Icc (t₀+τ/2) Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
      ContactPath ax field t₀ T ε m₀ M₀ B Lp ∧
      (∀ j : ℝ, 0 < j → ∀ v ∈ Ico t₀ T, j ≤ c*(T-v) →
        SliceBound ax m base (Prod.fst '' K ∪ outer) field v (budget j)) ∧
      ξ ≤ win.tol ∧ ξ*(c/100) ≤ d/2 ∧
      (∃ Y : D → E, ContDiff ℝ ∞ Y ∧
        (∀ i, Function.Periodic Y (ax.period i)) ∧
        (∀ v ∈ Icc t₀ Tmax, SliceBound ax m base outer Y v Dext) ∧
        (∀ x, θ x ∈ Ico t₀ T → 2*d < |l x-center| → field =ᶠ[𝓝 x] Y)) := by
  classical
  obtain ⟨α,ref,win,L₀,ha,upper,hL₀,chooseAxis⟩ :=
    comparison_cusp_keep_exterior (e := e) (t := t) (a := a) (y := y) (θ := θ) (l := l)
      wave tail laws hs pos symm hnorm hd p hv hadj room
  refine ⟨α,ref,win,L₀,ha,upper,hL₀,?_⟩
  intro ν hν lo up ax span
  obtain ⟨d,σ,hD,hσ,size,selectTime⟩ := chooseAxis ν hν ax span
  obtain ⟨σ',hσ',Z,sZ,pZ,atTime⟩ := Reg.fixed_restart (ref := ref) (d := d)
    ax wave tail ha upper hD
  refine ⟨d,min σ σ',hD,lt_min hσ hσ',(min_le_left _ _).trans size,?_⟩
  intro center cut
  refine ⟨Z,sZ,pZ,?_⟩
  intro τ hτ times tstar t₀ Tmax C c U₀ g₀ v₁ g₂
  obtain ⟨short,hshort⟩ := le_min_iff.mp times
  have agree := atTime τ hτ hshort
  obtain ⟨N₀,selectOrder⟩ := selectTime τ hτ short
  refine ⟨agree,N₀,?_⟩
  intro N hN k L hL pre aux first second start stop restart finish left right widths widths₂
    P D₀ left₀ right₀ geo geo₂ eqns eqC margin entrance boxStart boxFinish
    m inst base Ω outer sb compact safe sub buffer lc nearby η hη localSolve
  have range (q) := margin q (Metric.mem_closedBall_self pre.pos.le)
  have before : τ < tstar := (short.trans size).trans_lt ref.time
  have time : t₀ ∈ Ico 0 tstar := ⟨(sub_pos.mpr before).le,sub_lt_self _ hτ⟩
  obtain ⟨pad,hpad,old,_⟩ := geo.pre_tube wave ha upper time range
  have room (s) (_hs : s ∈ Icc pre.start pre.stop) (z) :
      Metric.closedBall (v₁ (Reg.liftCell pre.lo pre.up (Axes.origin e t) ax.L s z))
        pre.gap ⊆ pre.sys.W := margin _
  have smooth : ContDiff ℝ ∞ g₂ :=
    Reg.modify_smooth U₀ (Reg.restartCut_smooth l center hD) old.smooth
  have per (i) : Function.Periodic g₂ (ax.period i) := by
    intro x
    have same : v₁ (x + ax.period i) = v₁ x := old.per i x
    dsimp only [g₂,Reg.modify,cut,Reg.restartCut]
    rw [same,map_add,(ax.common_period i).2,add_zero]
  have near := nearby.trace sZ smooth (fun x hx => agree x (hx.trans restart))
  obtain ⟨M,hLM,hM,ref₁,ref₂⟩ :=
    Reg.choose_reference ax pre aux old.smooth room smooth per near buffer span
  obtain ⟨ρ,δ,ξ₀,ε,m₀,M₀,B,Lp,budget,Dext,hρ,hρc,hδ,hξ₀,hε,hm,hbig,hB,hLp,sep,run⟩ :=
    selectOrder N hN M (hL.trans hLM) (pre.withLevel M hM) (aux.withLevel M hM)
      (first.raiseLevel hM) (second.raiseLevel hM) start stop restart finish left right widths
      widths₂ P D₀ left₀ right₀ (geo.raiseLevel hM) (geo₂.raiseLevel hM) eqns eqC range ref₁
      entrance boxStart boxFinish ref₂ m base Ω outer sb compact safe sub (lc.raiseLevel hM)
      (Reg.raiseNeighbor near hM) η hη (Reg.raiseEarly localSolve hM)
  refine ⟨ρ,δ,ξ₀,ε,m₀,M₀,B,Lp,budget,Dext,hρ,hρc,hδ,hξ₀,hε,hm,hbig,hB,hLp,sep,?_⟩
  intro ξ hx tiny f₀ hf outside periodic mass
  obtain ⟨T,U,field,seg,ev,result⟩ := run ξ hx tiny f₀ hf outside periodic mass
  exact ⟨T,U,field,Reg.lowerSegment hM seg,Reg.lowerEvolution hM ev,result⟩

end
end Cusp.StripNorm

#print axioms Cusp.StripNorm.maximal_cusp_keep_exterior

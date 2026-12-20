import EarlyUniform
import EarlyRestart
import PlaneEvolution
import SmoothResult
import ProfileTime
import AwayEnergy
import ArcPropagation

/-!
# The two comparison cells with fixed derivative bounds

The constants are fixed before the choice of perturbation. We construct
the two comparison fields and the maximal physical evolution, and we
derive the two side comparisons by finite propagation. The last bound
is uniform on slices whose spacing stays above a prescribed number.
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
theorem comparison_cusp_keep_exterior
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
    (∀ q, f q ∈ pre.sys.W) → pre.Reference v₁ →
    Reg.BoxContains ax first t₀ (C.m t₀) (C.M t₀) →
    Reg.BoxContains ax second t₀ (C.m t₀) (C.M t₀) →
    Reg.BoxContains ax second Tmax (C.m Tmax) (C.M Tmax) →
    Reg.ReferenceTube ax aux g₂ →
    ∀ (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m] (base : D → E) (Ω outer : Set E),
    ContDiff ℝ ∞ base → IsCompact outer → (Prod.fst '' K ∪ outer ⊆ Ω) → pre.sys.W ⊆ Ω →
    Reg.LocalTheory ax aux b A Ω m base → Reg.NeighborSolve ax aux g₂ outer m base →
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
  obtain ⟨α,ha,upper⟩ := wave.backward_time tail
  obtain ⟨M,H,test⟩ := uniform_test p (fun z hz => (hs z hz).continuousAt.continuousWithinAt)
    pos symm
  obtain ⟨ref,win,σ₁,L₀,h₁,h₁r,hL₀,step⟩ := test.regular_cusp
    (e := e) (t := t) (a := a) (y := y) (θ := θ) (l := l) wave laws hs hnorm hd p hv hadj room
  refine ⟨α,ref,win,L₀,ha,upper,hL₀,?_⟩
  intro ν hν lo up ax span
  obtain ⟨d,σ₂,hD,h₂,clear⟩ := ref.center_window wave ν hν
  obtain ⟨σ₃,h₃,O,sm,planar,valid⟩ := Reg.outer_profile ax wave tail d hD
  refine ⟨d,min σ₁ (min σ₂ (σ₃/2)),hD,lt_min h₁ (lt_min h₂ (half_pos h₃)),
    (min_le_left _ _).trans h₁r,?_⟩
  intro center cut τ hτ short tstar t₀ Tmax C c U₀ g₀ v₁ g₂
  obtain ⟨short₁,short'⟩ := le_min_iff.mp short
  obtain ⟨short₂,short₃⟩ := le_min_iff.mp short'
  have rad := short₁.trans h₁r
  have before : τ < tstar := rad.trans_lt ref.time
  have time : t₀ ∈ Ico 0 tstar := ⟨(sub_pos.mpr before).le,sub_lt_self _ hτ⟩
  have later : t₀ < Tmax := time.2.trans (lt_add_of_pos_right _ hτ)
  have sep := clear τ hτ short₂
  have sep' (s) (hs : s ∈ Icc t₀ Tmax) := And.intro (sep s hs).1 (sep s hs).2.1
  obtain ⟨N₀,estimate⟩ := step ax τ hτ short₁ span
  refine ⟨N₀,?_⟩
  intro N hN k L hL pre aux first second start stop restart finish left right widths widths₂
    P D₀ left₀ right₀ geo geo₂ eqns eqC range room₁ entrance boxStart boxFinish solve
    m inst base Ω outer sb compact safe sub lc near η hη localSolve
  letI := FiniteDimensional.complete ℝ E
  have hg : ContDiff ℝ ∞ g₀ := wave.smooth.comp l.contDiff
  have smoothCut := Reg.restartCut_smooth l center hD
  have spatial : ∀ i, i ≠ t → ∃ w, ax.L w = e i := by
    intro i hi
    rcases ax.dirs i hi with rfl | ⟨j,rfl⟩
    · exact ⟨_,ax.normal⟩
    · exact ⟨_,ax.transverse j⟩
  have join : Reg.Handoff pre aux first t₀ cut :=
    ⟨start,stop,restart,left,right,spatial,smoothCut⟩
  obtain ⟨ρ,d₁,hρ,hρc,hd₁,bound⟩ := estimate N hN L hL pre aux first second cut join
  obtain ⟨refSeg,Z,auxRef,room₂,per₂,slabs⟩ :=
    geo.references (ref := ref) geo₂ wave ha upper hD time range
      (fun q => lc.inside (sub (range q))) O sm planar valid (short₃.trans_lt (half_lt_self h₃))
      stop restart finish widths₂ sep entrance boxStart boxFinish solve
  obtain ⟨d₄,hd₄,advance⟩ := geo.automatic_advance start refSeg hg hη localSolve
  obtain ⟨d₂,D₂,hd₂,data⟩ := geo.data join left₀ right₀ widths widths₂ refSeg room₁
    hg U₀ Z auxRef room₂ per₂ near hη
  obtain ⟨lower,upper₁⟩ := first.d.outer (pre.times.trans_eq stop)
  obtain ⟨d₃,hd₃,prior⟩ := geo.early_uniform start
    (((lower.trans left) ax.k).trans_lt left₀) (right₀.trans_le ((right.trans upper₁) ax.k))
    widths refSeg room₁ hg hη
  obtain ⟨ξ₁,ε,m₀,M₀,B,Lp,hξ₁,hε,hm₀,hM₀,hB,hLp,path⟩ := test.contact_path p.compact wave ax win
  have hc : 0 < c := ref.positive
  let ξ₀ := min (min 1 win.tol) (min ξ₁ (min τ (d/2/(c/100))))
  have hξ₀ : 0 < ξ₀ :=
    lt_min (lt_min one_pos win.positive) (lt_min hξ₁ (lt_min hτ (by positivity)))
  let δ := min d₁ (min d₂ (min d₃ d₄))
  have hδ : 0 < δ := lt_min hd₁ (lt_min hd₂ (lt_min hd₃ hd₄))
  have away (j : ℝ) (hj : 0 < j) := geo₂.away_energy (S := S) (ref := ref)
    wave p.compact m base sb hD sep' D₂ hj
  choose! budget est using away
  refine ⟨ρ,δ,ξ₀,ε,m₀,M₀,B,Lp,budget,D₂,hρ,hρc,hδ,hξ₀,hε,hm₀,hM₀,hB,hLp,(fun v hv => (sep' v hv).1),?_⟩
  intro ξ hx tiny f₀ hf outside periodic mass
  obtain ⟨a₁,a₂⟩ := le_min_iff.mp tiny
  obtain ⟨hx',tol⟩ := le_min_iff.mp a₁
  obtain ⟨tiny₁,a₃⟩ := le_min_iff.mp a₂
  obtain ⟨hτξ,hcut⟩ := le_min_iff.mp a₃
  have cutoff : ξ*(c/100) ≤ d/2 := (le_div_iff₀ (by positivity : 0 < c/100)).mp hcut
  have small := mul_le_of_le_one_left hδ.le hx'
  have reduced : ξ*δ ≤ min d₂ (min d₃ d₄) := small.trans (min_le_right _ _)
  have rest := reduced.trans (min_le_right _ _)
  have flow := advance f₀ hf periodic outside (mass.trans (pow_le_pow_left₀ (mul_nonneg hx hδ.le)
    (rest.trans (min_le_right _ _)) 2))
  obtain ⟨U,seg,early,ε',he,Y,prepared,tube,trace,rangeY,finite,cont,energy⟩ :=
    data f₀ hf outside flow (mass.trans (pow_le_pow_left₀ (mul_nonneg hx hδ.le)
      (reduced.trans (min_le_left _ _)) 2))
  have controlled := prior f₀ hf outside (mass.trans (pow_le_pow_left₀ (mul_nonneg hx hδ.le)
    (rest.trans (min_le_left _ _)) 2)) U seg
  have seg' : Reg.Segment ax pre f₀ t₀ U := stop ▸ seg
  obtain ⟨old,T,field,ev⟩ := geo₂.evolve lc eqns eqC sub (sub_pos.mpr before) later seg'
  rw [restart,finish] at tube rangeY finite cont energy
  rw [restart] at trace
  obtain ⟨agree,run,read,slices,cover⟩ := geo₂.plane_run (ref := ref) lc ev sb compact safe
    hD he sep' old tube trace rangeY finite cont
  have original := early.mass_eq (refSeg.cauchy start) spatial hf hg
  rw [start] at original
  have initial := original.le.trans (mass.trans (pow_le_pow_left₀ (mul_nonneg hx hδ.le)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hx) 2))
  have result := bound T ξ ev.positive hx hx' tol U v₁ Y Z prepared initial field
    (fun x h => ev.smooth x ⟨h.1,h.2.trans_le (min_le_left _ _)⟩)
    slabs agree run read slices cover
  refine ⟨T,U,field,seg',ev,controlled.2,result,?_⟩
  obtain ⟨roots,_,_,h,g,J,align,same,ok,labels,en,late,err,G,P₁,_,_,_,_,_,_,_,
    shape,along,rates,_,z,zero,_,_,gaps⟩ := result
  have times : Ico t₀ (min T Tmax) ⊆ Icc (tstar-ref.r) (tstar+ref.r) :=
    fun _ h => ⟨(sub_le_sub_left rad _).trans h.1,
      (h.2.le.trans (min_le_right _ _)).trans (add_le_add le_rfl rad)⟩
  have cp := path times hx' tiny₁ roots ok same (fun v s hs => (en v s hs).2.2)
    labels shape along rates late z zero
  have close : ξ*(ρ/2)/c ≤ τ/2 := by
    rw [div_le_iff₀ hc]
    apply (mul_le_mul_of_nonneg_left (show ρ/2 ≤ c/2 by linarith only [hρc,hc]) hx).trans
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hτξ hc.le) (by norm_num)
  have firstTime : t₀+τ/2 ≤ T := by
    have htime : |T-tstar| ≤ τ/2 := err.trans close
    dsimp only [t₀]
    linarith only [(abs_le.mp htime).1]
  refine ⟨⟨firstTime,ev.last⟩,err,cp,?_,tol,cutoff,?_⟩
  · intro j hj
    exact est j hj ev he old tube trace rangeY finite energy roots align ok labels
      (fun v => (en v v ⟨v.property.1,le_rfl⟩).1)
      (fun v => (en v v ⟨v.property.1,le_rfl⟩).2.2.trans cutoff)
      (fun s hs => (gaps s hs).1)
  · refine ⟨Y,tube.smooth,tube.per,fun v hv => ⟨rangeY v hv,finite v hv,energy v hv⟩,?_⟩
    intro x hx far
    let i : Ico t₀ T := ⟨θ x,hx⟩
    have now : θ x ∈ Icc t₀ (i : ℝ) := ⟨hx.1,le_rfl⟩
    have active : θ x ∈ Icc t₀ Tmax := ⟨hx.1,hx.2.le.trans ev.last⟩
    have apart : d+ν*|θ x-t₀| < |l x-center| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have travel : ν * (θ x - t₀) ≤ d := (sep' (θ x) active).2
      exact (show d + ν * (θ x - t₀) ≤ 2*d by linarith only [travel]).trans_lt far
    have comp := geo₂.arc_propagation hD he ev.start later ev.positive ev.last
      old tube (f x₀) trace ev.smooth ev.per ev.early ev.seam
      (fun z hz => (ev.phys z hz).2) i
    have sf := (ev.prefix i).1.smooth
    exact (prefixField_germ θ (e t) t₀ T field i ev.start now).symm.trans
      ((comp.2 x now apart).germ sf tube.smooth)

end
end Cusp.StripNorm

#print axioms Cusp.StripNorm.comparison_cusp_keep_exterior

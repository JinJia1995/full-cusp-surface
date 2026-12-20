import MaximalCusp
import RestartTime
import StateDomain
import PhysicalSystem
import PhysicalBoxes
import OriginalDomain
import JoinField

/-!
# The physical lifespan of a smooth perturbation

This proof uses only existence and uniqueness from the local Cauchy
problem. It treats the given trace itself. The field obtained by
joining the two smooth solutions on their common neighborhood solves
the original equation, and every competing smooth solution in the
given state domain agrees with it throughout their common interval.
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

set_option maxHeartbeats 32000000 in
theorem smooth_cusp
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
    Reg.CauchyTheory ax b A Ω m (f ∘ l) →
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ ref.r ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar-τ
    let Tmax := tstar+τ
    let c := ref.c
    let g₀ := f ∘ l
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ q₁ q₂ : Point n, q₁ ax.k < P-D₀ ∧ P+D₀ < q₂ ax.k ∧
      (∀ i, i ≠ ax.k → q₂ i-q₁ i = up i-lo i) ∧
    ∃ ρ δ ξ₀ ε m₀ M₀ B Lp : ℝ,
    0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧ 0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B ∧ 0 < Lp ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
    ∀ g : D → E, ContDiff ℝ ∞ g →
    (∀ x, θ x = 0 → D₀ ≤ |l x-P| → g x = g₀ x) →
    (∀ i, Function.Periodic g (ax.period i)) →
    Reg.mass e t N q₁ q₂ (Axes.origin e t) ax.L g g₀ 0 ≤ (ξ*δ)^2 →
    ∃ (T : ℝ) (V : D → E),
      T ∈ Ico (t₀+τ/2) Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧ |T-tstar| ≤ ξ/100 ∧
      (∀ x, θ x = 0 → V x = g x) ∧ (∀ i, Function.Periodic V (ax.period i)) ∧
      (∀ x, θ x ∈ Ico 0 T → V x ∈ Ω ∧ ContDiffAt ℝ ∞ V x ∧
        Reg.PhysicalEquation e t a y b A V x) ∧
      Reg.SmoothLifespan ax b A Ω g T V ∧
      SingularPath ax V t₀ T ε m₀ M₀ B Lp ∧
      (∃ z : Icc lo up, ∃ q : ℝ, |q| ≤ B ∧ ∀ G : D → E,
        ContDiffAt ℝ 1 G (ax.labelLine T z q) →
        ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z q), θ x ∈ Ioo t₀ T → G x = V x)) ∧
      ∃ F : D → E, (∀ x, θ x ∈ Ioo 0 T → V =ᶠ[𝓝 x] F) ∧
        SmoothResult ax win S A N F τ T ξ ρ := by
  classical
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨α,ref,win,L₀,ha,upper,_,chooseAxis⟩ :=
    maximal_cusp (e := e) (t := t) (a := a) (y := y) (θ := θ) (l := l)
      wave tail laws hs pos symm hnorm hd p hv hadj room
  refine ⟨ref,win,?_⟩
  intro lo up ax inj span m inst lc
  obtain ⟨X,hX,sub,project,segments⟩ := Reg.compact_states ho (p.compact.image continuous_fst)
    proj wave.smooth.continuous stationary inside
  let G := interior X
  have small := lc.restrict (show G ⊆ Ω from interior_subset.trans sub)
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
  refine ⟨σ',pos',le.trans size,?_⟩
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
  obtain ⟨η,hη,before⟩ := geo.solve_before small states wave ha upper stationary time stop
    widths hN hl hr margin
  have both := union_subset project safe
  have hg : ContDiff ℝ ∞ g₀ := wave.smooth.comp l.contDiff
  obtain ⟨ρ,δ,ξ₀,ε,m₀,M₀,B,Lp,_,hρ,hρc,hδ,hξ₀,hε,hm,hM,hB,hLp,solve⟩ :=
    chooseOrder N large L (le_max_left _ _) pre aux first second start stop restart finish
      left right widths widths₂ P D₀ left₀ right₀ geo geo₂ eqns eqC margin entrance boxStart boxFinish
      m g₀ G outer hg compact both states buffer (small.local_theory isOpen_interior geo₂ domain₂)
      run η hη before
  refine ⟨pre.lo,pre.up,h₁,h₂,widths,ρ,δ,min ξ₀ τ,ε,m₀,M₀,B,Lp,
    hρ,hρc,hδ,lt_min hξ₀ hτ,hε,hm,hM,hB,hLp,?_⟩
  intro ξ hx hξ g sg out per mass
  obtain ⟨smallξ,bξ⟩ := le_min_iff.mp hξ
  obtain ⟨T,U,F,seg,ev,_,result,life,err,contact,_⟩ := solve ξ hx smallξ g sg out per mass
  have hc : 0 < c := ref.positive
  have precise : |T-tstar| ≤ ξ/100 := by
    apply err.trans
    rw [div_le_iff₀ hc]
    have := mul_le_mul_of_nonneg_left hρc hx
    linarith only [this]
  have last : T < Tmax := by
    have close := (le_abs_self _).trans precise
    unfold Tmax
    linarith only [close,bξ,hτ]
  let V := Reg.full θ t₀ U F
  obtain ⟨initial,periodic,smooth,eq,early,late⟩ := ev.joined seg eqns eqC states domain₂
  have phys (x) (hx : θ x ∈ Ico 0 T) :
      V x ∈ Ω ∧ ContDiffAt ℝ ∞ V x ∧ Reg.PhysicalEquation e t a y b A V x := by
    refine ⟨sub (interior_subset ?_),smooth x hx.2,(geo₂.law.equation (eq x hx).2).self_of_nhds⟩
    rcases le_or_gt (θ x) t₀ with h | h
    · rw [show V x = U x from (early x h).eq_of_nhds]
      exact states (seg.tube.phys x ⟨hx.1,h⟩).1
    · rw [show V x = F x from (late x ⟨ht.trans h,hx.2⟩).eq_of_nhds]
      exact (ev.phys x ⟨h.le,hx.2⟩).1
  have path : SingularPath ax V t₀ T ε m₀ M₀ B Lp := by
    obtain ⟨z,X,bounded,lip,grad⟩ := contact
    have bounds : CuspBounds t₀ T ε m₀ M₀ X
        (fun v x => directional e a V (ax.labelLine v z x)) := by
      intro v hv x near
      have same := late (ax.labelLine v z x) (by
        rw [(ax.labelLine_coord v z x).1]
        exact ⟨ht.trans_le hv.1,hv.2⟩)
      dsimp only [V]
      rw [Reg.directional_germ e a same]
      exact grad v hv x near
    exact ⟨z,X,bounded,lip,bounds,bounds.diverges ev.positive hε.le hm⟩
  exact ⟨T,V,⟨life.1,last⟩,err,precise,initial,periodic,phys,
    lc.first_singularity span initial periodic phys ht ev.positive path,
    path,path.no_extension ev.positive,F,late,result⟩

end
end Cusp.StripNorm

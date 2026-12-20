import GlobalTube
import MaximalInterval

/-!
# A maximal physical field extending the entrance solution

The entrance solution continues for a short time beyond the joining
slice. Uniqueness identifies it with the maximal field on this overlap.
Thus the two fields agree on a neighborhood of the joining slice. At a
later point we take a closed prefix ending strictly after that point,
so its solution also gives the field on a neighborhood.
-/
namespace Cusp.Reg
open Set Filter Chain Normal SimpleWave Strip StripNorm
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {ν : ℝ}

set_option maxHeartbeats 2000000 in
theorem Geometry.physical_max (geo : Geometry ax aux b A ν)
    {Ω : Set E} (inside : Ω ⊆ aux.sys.W) {s r : ℝ} (hs : 0 < s)
    {U : D → E} (initial : Tube ax aux 0 s U)
    (start : ∃ q, s < q ∧ q ≤ r ∧ CauchyStep e t a y b A ax.period Ω ax.cylinder s q
      (fun z => U (ax.cylinder s z)) U)
    (unique : ∀ p q : ℝ, s ≤ p → p ≤ r → s ≤ q → q ≤ r → ∀ V W : D → E,
      CauchyStep e t a y b A ax.period Ω ax.cylinder s p (fun z => U (ax.cylinder s z)) V →
      CauchyStep e t a y b A ax.period Ω ax.cylinder s q (fun z => U (ax.cylinder s z)) W →
      ∀ x, θ x ∈ Icc s (min p q) → V x = W x) :
    ∃ T : ℝ, s < T ∧ T ≤ r ∧
      (∀ q, Reachable e t a y b A ax.period Ω ax.cylinder s r U q → q ≤ T) ∧
      ∃ field : D → E, (∀ x, θ x ∈ Ioo 0 T → ContDiffAt ℝ ∞ field x) ∧
        (∀ i, Function.Periodic field (ax.period i)) ∧
        (∀ x, θ x ∈ Ioc 0 s → field x = U x) ∧
        (∀ x, θ x = s → field =ᶠ[𝓝 x] U) ∧
        ∀ x, θ x ∈ Ico s T → field x ∈ Ω ∧ aux.Physical field x := by
  classical
  obtain ⟨q,after,before,first⟩ := start
  have reach : Reachable e t a y b A ax.period Ω ax.cylinder s r U q :=
    ⟨after.le,before,U,first⟩
  obtain ⟨T,long,cap,maximal,F,extend⟩ := maximal_interval θ ⟨q,after,reach⟩ unique
  let field : D → E := fun x => if θ x ∈ Ico s T then F x else U x
  have agree (x : D) (hx : θ x < q) : field x = U x := by
    by_cases live : θ x ∈ Ico s T
    · obtain ⟨p,hp,pr,V,sol,eq⟩ := extend (θ x) live.1 live.2
      rw [show field x = F x from if_pos live,eq x ⟨live.1,le_rfl⟩]
      exact unique p q (live.1.trans hp.le) pr after.le before V U sol first x
        ⟨live.1,le_min hp.le hx.le⟩
    · exact if_neg live
  have prior (x : D) (hx : θ x ≤ s) : field =ᶠ[𝓝 x] U :=
    ((θ.continuous.tendsto x).eventually (gt_mem_nhds (hx.trans_lt after))).mono
      fun y hy => agree y hy
  have point (x : D) (hx : θ x ∈ Ioo 0 T) :
      ContDiffAt ℝ ∞ field x ∧ directional e t field x +
        (∑ j, aux.C j (field x) (directional e (aux.dir j) field x)) = 0 := by
    obtain ⟨V,germ,smooth,law⟩ : ∃ V : D → E, field =ᶠ[𝓝 x] V ∧ ContDiffAt ℝ ∞ V x ∧
        directional e t V x + (∑ j, aux.C j (V x) (directional e (aux.dir j) V x)) = 0 := by
      rcases le_or_gt (θ x) s with early | late
      · exact ⟨U,prior x early,initial.smooth.contDiffAt,
          (initial.phys x ⟨hx.1.le,early⟩).2.self_of_nhds⟩
      · obtain ⟨v,mid,lt⟩ := exists_between hx.2
        obtain ⟨p,hp,_,W,sol,eq⟩ := extend v (late.trans mid).le lt
        obtain ⟨_,smooth,law⟩ := sol.full geo.span x ⟨late.le,(mid.trans hp).le⟩
        refine ⟨W,?_,smooth,?_⟩
        · filter_upwards [(θ.continuous.tendsto x).eventually (Ioo_mem_nhds late mid)] with y hy
          exact (show field y = F y from if_pos ⟨hy.1.le,hy.2.trans lt⟩).trans
            (eq y ⟨hy.1.le,hy.2.le⟩)
        · rw [geo.law (W x) (fun i => directional e i W x),← add_assoc]
          exact law
    have deriv (i : κ) : directional e i field x = directional e i V x :=
      (Germ.mixed_eventuallyEq e [i] germ).eq_of_nhds
    refine ⟨smooth.congr_of_eventuallyEq germ,?_⟩
    simp only [deriv,germ.eq_of_nhds]
    exact law
  refine ⟨T,long,cap,maximal,field,fun x hx => (point x hx).1,?_,
    fun x hx => agree x (hx.2.trans_lt after),fun x hx => prior x hx.le,?_⟩
  · intro i x
    have clock : θ (x + ax.period i) = θ x := by rw [map_add,(ax.common_period i).1,add_zero]
    by_cases live : θ x ∈ Ico s T
    · obtain ⟨_,_,_,V,sol,eq⟩ := extend (θ x) live.1 live.2
      have mem : θ (x + ax.period i) ∈ Icc s (θ x) := by rw [clock]; exact ⟨live.1,le_rfl⟩
      unfold field
      rw [clock,if_pos live,if_pos live,eq _ mem,eq x ⟨live.1,le_rfl⟩,sol.2.1 i x]
    · unfold field
      rw [clock,if_neg live,if_neg live,initial.per i x]
  · intro x hx
    obtain ⟨p,hp,_,V,sol,eq⟩ := extend (θ x) hx.1 hx.2
    have mem : field x ∈ Ω := by
      rw [show field x = F x from if_pos hx,eq x ⟨hx.1,le_rfl⟩]
      exact (sol.full geo.span x ⟨hx.1,hp.le⟩).1
    refine ⟨mem,inside mem,?_⟩
    filter_upwards [(θ.continuous.tendsto x).eventually
      (Ioo_mem_nhds (hs.trans_le hx.1) hx.2)] with y hy
    exact (point y hy).2

end Cusp.Reg

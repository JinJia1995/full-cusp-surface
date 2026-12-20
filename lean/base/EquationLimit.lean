import GlobalTube

/-!
# Passing the physical equation to a limit

At one point, convergence of the values and the first derivatives
determines the limiting equation at that point. The compact state
set contains the limiting value, so every coefficient is continuous
there. To obtain the equation on a neighborhood we apply the pointwise
argument at each point of that neighborhood. The index after which
the approximating equation holds may depend on the point.
-/
namespace Cusp.Reg.Region
open Filter Chain SimpleWave Strip
open scoped Topology

variable {D : Type*} {ι κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}

theorem equation_limit (aux : Region e t (Axes.origin e t) ax.L E k N L)
    {U : ℕ → D → E} {V : D → E} {x : D}
    (phys : ∀ᶠ i in atTop, aux.Physical (U i) x)
    (values : Tendsto (fun i => U i x) atTop (𝓝 (V x)))
    (jets : ∀ j : κ, Tendsto (fun i => directional e j (U i) x) atTop
      (𝓝 (directional e j V x))) :
    V x ∈ aux.sys.W ∧
      directional e t V x + ∑ j, aux.C j (V x) (directional e (aux.dir j) V x) = 0 := by
  have mem := aux.sys.compact.isClosed.mem_of_tendsto values (phys.mono fun _ h => h.1)
  have eval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have term (j : Fin (n+1)) :
      Tendsto (fun i => aux.C j (U i x) (directional e (aux.dir j) (U i) x)) atTop
        (𝓝 (aux.C j (V x) (directional e (aux.dir j) V x))) := by
    have coeff : Tendsto (fun i => aux.C j (U i x)) atTop (𝓝 (aux.C j (V x))) :=
      (aux.sys.hC j _ mem).continuousAt.tendsto.comp values
    exact (eval.tendsto _).comp (coeff.prodMk_nhds (jets (aux.dir j)))
  have flux := tendsto_finset_sum Finset.univ (fun j _ => term j)
  refine ⟨mem,tendsto_nhds_unique_of_eventuallyEq ((jets t).add flux) tendsto_const_nhds ?_⟩
  filter_upwards [phys] with i hi
  exact hi.2.self_of_nhds

theorem physical_limit (aux : Region e t (Axes.origin e t) ax.L E k N L)
    {U : ℕ → D → E} {V : D → E} {x : D}
    (phys : ∀ᶠ y in 𝓝 x, ∀ᶠ i in atTop, aux.Physical (U i) y)
    (values : ∀ᶠ y in 𝓝 x, Tendsto (fun i => U i y) atTop (𝓝 (V y)))
    (jets : ∀ᶠ y in 𝓝 x, ∀ j : κ, Tendsto (fun i => directional e j (U i) y) atTop
      (𝓝 (directional e j V y))) :
    aux.Physical V x := by
  refine ⟨(aux.equation_limit phys.self_of_nhds values.self_of_nhds jets.self_of_nhds).1,?_⟩
  filter_upwards [phys,values,jets] with y hy hv hj
  exact (aux.equation_limit hy hv hj).2

end Cusp.Reg.Region

import SlabComparison
import SlabExtension
import PrefixLimit

/-!
# Passage to the limit on every interval strictly before contact

For v < T choose b and r with v < b < r < T. Every sufficiently late
representative then exists past r. The distance r-b yields one slice
bound on [0,b], so the local comparison has constants independent of
both indices. Smooth continuations are only used to apply the comparison
lemma. On the original interval equality holds as germs.
-/
namespace Cusp.Cartesian
open Set Filter SimpleWave StripNorm Chain Weights
open scoped ContDiff Topology

variable {n : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

theorem tail_uniform {X Y : Type} [MetricSpace Y] {S : Set X} {U V : ℕ → X → Y}
    (c : UniformCauchySeqOn U atTop S) (same : ∀ᶠ i in atTop, ∀ x ∈ S, U i x = V i x) :
    UniformCauchySeqOn V atTop S := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp same
  refine Metric.uniformCauchySeqOn_iff.mpr ?_
  intro ε hε
  obtain ⟨j,hj⟩ := Metric.uniformCauchySeqOn_iff.mp c ε hε
  refine ⟨max k j,?_⟩
  intro u hu v hv x hx
  obtain ⟨ku,ju⟩ := max_le_iff.mp hu
  obtain ⟨kv,jv⟩ := max_le_iff.mp hv
  rw [← hk u ku x hx,← hk v kv x hx]
  exact hj u ju v jv x hx

variable {k N : ℕ} {L : ℝ} {hr : 0 < R} {hp : ∀ i, 0 < period i}
  {aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N L}
  {p : Normal.Symbols (Fin n) E}

set_option maxHeartbeats 3400000 in
theorem prefix_comparison (sys : Branch.Symmetric A p.D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    (law : aux.Compatible (some 0) (fun i : Fin n => some i.succ) p A)
    (compact : IsCompact H) (safe : H ⊆ Ω)
    {c : ℝ} {Tᵢ : ℕ → ℝ} {fᵢ W : ℕ → Space n → E}
    (app : PastApproximation (axes hr period hp) aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c Tᵢ fᵢ W)
    (hc : 0 < c) (init : SliceCauchy (axes hr period hp) (cylinderVolume hr period hp) W 0)
    {b r : ℝ} (hb : 0 ≤ b) (gap : b < r) (live : ∀ᶠ i in atTop, r < Tᵢ i)
    (a : ℝ) (ha : 0 < a) :
    let S := {x | time n x ∈ Icc 0 b ∧ |longitudinal n x| ≤ a}
    UniformCauchySeqOn W atTop S ∧ UniformCauchySeqOn (fun i => fderiv ℝ (W i)) atTop S := by
  intro S
  obtain ⟨V,sm,per,same⟩ := slab_extensions app.per app.past (live.mono fun _ hi => gap.trans hi)
  have start : SliceCauchy (axes hr period hp) (cylinderVolume hr period hp) V 0 :=
    init.eventually_germ (same.mono fun _ hi x hx => hi x (hx.trans_le hb))
  obtain ⟨M,bound⟩ := app.bound (c*(r-b)) (mul_pos hc (sub_pos.mpr gap))
  have good : ∀ᶠ i in atTop, ∀ x, time n x ∈ Icc 0 b →
      (∀ᶠ y in 𝓝 x, equation A p.D (V i) y) ∧
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal n) H (V i) (time n x) M := by
    filter_upwards [live,same] with i hi eq
    intro x hx
    have here : time n x ∈ Ico 0 (Tᵢ i) := ⟨hx.1,hx.2.trans_lt (gap.trans hi)⟩
    have dist : r-b ≤ Tᵢ i-time n x := sub_le_sub hi.le hx.2
    refine ⟨?_,(bound i _ here (mul_le_mul_of_nonneg_left dist hc.le)).germ
      (fun z hz => eq z (hz.trans_le hx.2))⟩
    have eqn : ∀ᶠ y in 𝓝 x, equation A p.D (W i) y :=
      law.equation (app.phys i x here).2
    filter_upwards [eqn, (eq x hx.2).eventuallyEq_nhds] with y sol hg
    unfold equation at *
    rw [hg.eq_of_nhds,hg.fderiv_eq (𝕜 := ℝ)]
    exact sol
  obtain ⟨values,jets⟩ := slab_comparison hr hp sys prof compact safe b hb M V sm per start good a ha
  exact ⟨tail_uniform values (same.mono fun _ hi x hx => (hi x hx.1.2).eq_of_nhds),
    tail_uniform jets (same.mono fun _ hi x hx => (hi x hx.1.2).fderiv_eq (𝕜 := ℝ))⟩

set_option maxHeartbeats 2400000 in
theorem prefix_convergence (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (sys : Branch.Symmetric A p.D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    {G : Set E} (sub : G ⊆ Ω)
    (law : aux.Compatible (some 0) (fun i : Fin n => some i.succ) p A) :
    PrefixConvergence (axes hr period hp) aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) G := by
  intro H compact safe c Tᵢ fᵢ W T app hc times init v hv
  obtain ⟨b,hv₁,hb⟩ := exists_between hv.2
  obtain ⟨r,gap,hrT⟩ := exists_between hb
  have compare := prefix_comparison sys prof law compact (safe.trans sub) app hc init
    (hv.1.trans hv₁.le) gap (times _ hrT)
  have box (x : Space n) (hx : time n x = v) :
      {z | time n z ≤ b ∧ |longitudinal n z| ≤ |longitudinal n x|+1} ∈ 𝓝 x := by
    exact inter_mem ((time n).continuous.continuousAt (x := x) |>.eventually
      (ge_mem_nhds (hx.trans_lt hv₁))) ((longitudinal n).continuous.abs.continuousAt (x := x)
        |>.eventually (ge_mem_nhds (lt_add_one _)))
  constructor
  · intro x hx
    apply values_from_cauchy
    refine ⟨_,box x hx,(compare _ (by positivity : 0 < |longitudinal n x|+1)).1.mono ?_⟩
    exact fun _ hy => ⟨⟨hy.2,hy.1.1⟩,hy.1.2⟩
  · intro pos x hx
    let S := {z | time n z ∈ Icc 0 b ∧ |longitudinal n z| ≤ |longitudinal n x|+1}
    have mem : S ∈ 𝓝 x := by
      filter_upwards [box x hx, ((time n).continuous.tendsto x).eventually
        (le_mem_nhds (pos.trans_eq hx.symm))] with z hz ht
      exact ⟨⟨ht,hz.1⟩,hz.2⟩
    refine jets_from_cauchy ⟨S,mem,?_⟩ ⟨S,mem,compare _ (by positivity)⟩
    filter_upwards [times _ hb] with i hi
    exact fun z hz => app.past i z (hz.1.2.trans_lt hi)

end Cusp.Cartesian

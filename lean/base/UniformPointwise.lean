import PointwiseCusp

/-!
# Physical estimates uniform over the perturbed solutions

The product of the spacing and the longitudinal derivative is a
continuous function of the recovered state, even at zero spacing.
Compactness bounds this product before we choose a solution. A small
upper bound on the perturbation places every contact label in the
middle half of the label interval. The cubic lower bound then gives
one physical radius valid for every solution and every contact fiber.
-/
namespace Cusp.StripNorm
open Set Frame Chain FromGraph Normal SimpleWave Strip
noncomputable section

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K : Set (Q ι E)} {M H : ℝ}

/-- Writing V for the regular part of the longitudinal derivative,
the vector J • V + R equals J • ∂ₓU at a positive physical slope. -/
theorem UniformTest.recovered_gradient (test : UniformTest b S K M H) (hk : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {κ : Type} (a : κ) (y : ι → κ) (p : E × (κ → E)),
      recover a y b p ∈ K → 0 < b.ℓ (p.2 a) → (b.ℓ (p.2 a))⁻¹ * ‖p.2 a‖ ≤ B := by
  let F := fun q : Q ι E => q.2.1.1 • q.2.2.1 + b.R (Symbols.uk q)
  have uk : Continuous (Symbols.uk (ι := ι) (E := E)) :=
    continuous_fst.prodMk continuous_snd.fst.snd
  have pol : ContinuousOn (fun q => b.R (Symbols.uk q)) K := fun q hq =>
    ((test.regular q hq).R.continuousAt.comp uk.continuousAt).continuousWithinAt
  have cont : ContinuousOn F K :=
    (continuous_snd.fst.fst.smul continuous_snd.snd.fst).continuousOn.add pol
  obtain ⟨B,bound⟩ := hk.exists_bound_of_continuousOn cont
  refine ⟨max 1 B,lt_max_of_lt_left one_pos,?_⟩
  intro κ a y p mem pos
  have eq : F (recover a y b p) = (b.ℓ (p.2 a))⁻¹ • p.2 a := by
    let R := b.R (p.1,entrySlope a y b p)
    change (b.ℓ (p.2 a))⁻¹ • (p.2 a - b.ℓ (p.2 a) • R) + R = _
    rw [smul_sub,inv_smul_smul₀ pos.ne',sub_add_cancel]
  have hi := bound _ mem
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)] at hi
  exact hi.trans (le_max_right _ _)

variable {κ : Type} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {ref : Reference b f w x₀ K}

def UniformPointwise (ax : Axes e t a y θ l lo up ref.r) (win : ShapeWindow ref)
    {t₀ stop Tmax : ℝ} {r : D → Q ι E} {A : E → E →L[ℝ] E} {U₀ : E}
    (field : D → E)
    (g : Ico t₀ stop → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax)
    (T : ℝ) (G : Icc lo up → ℝ) (ε m M : ℝ) : Prop :=
  ∀ z, G z = 0 → ∀ v : Ico t₀ stop, let x₀ := (g v).φ (ax.point v z)
    ∀ x : ℝ, |x-x₀| ≤ ε →
      let Y := ax.labelLine v z
      let ρ := |b.ℓ (field (Y x) - field (Y x₀))|
      let τ := T-(v : ℝ)
      let D₁ := ‖directional e a field (Y x)‖
      let α := win.m/2/2
      let β := (win.M+win.m/2)/2
      α/3*ρ^3 + ref.c*τ*ρ ≤ |x-x₀| ∧ |x-x₀| ≤ β/3*ρ^3 + ((1+1/20)*ref.c)*τ*ρ ∧
      m/(τ+|x-x₀|^((2:ℝ)/3)) ≤ D₁ ∧ D₁ ≤ M/(τ+|x-x₀|^((2:ℝ)/3))

set_option maxHeartbeats 5500000 in
theorem UniformTest.uniform_pointwise (test : UniformTest b S K M H) (hk : IsCompact K)
    (ax : Axes e t a y θ l lo up ref.r) (win : ShapeWindow ref) :
    ∃ ξ₀ ε m M' : ℝ, 0 < ξ₀ ∧ 0 < ε ∧ 0 < m ∧ 0 < M' ∧
    ∀ {t₀ T Tmax ξ : ℝ} {r : D → Q ι E} {A : E → E →L[ℝ] E} {U₀ : E}
      {field : D → E} {J : ℝ → Icc lo up → ℝ} {G P : Icc lo up → ℝ} {C : Corridor}
      {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
      {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax},
    ξ ≤ ξ₀ → (∀ v : Ico t₀ (min T Tmax), RootRange ax b U₀ C field t₀ v K) →
    (∀ v, Realizes (h v) (g v)) → FieldLabels ax field C g J →
    Longitudinal ax win ξ G P → AlongLabels ax (fun _ => field) h g J G P ref.c →
    EulerianRate ax win field g T G → UniformPointwise ax win field g T G ε m M' := by
  let α := win.m/2/2
  let β := (win.M+win.m/2)/2
  let d := (1+1/20)*ref.c
  let L := (ref.c+win.L)/(100*ref.lower)
  have hL : 0 < L := div_pos (add_pos ref.positive win.lip) (mul_pos (by norm_num) ref.low)
  have hα : 0 < α := half_pos (half_pos win.lower)
  have hβ : 0 < β := half_pos (add_pos win.upper (half_pos win.lower))
  have hd : 0 < d := mul_pos (by norm_num) ref.positive
  have ha : 0 < α/3 := div_pos hα (by norm_num)
  have hr : 0 < win.r/2 := half_pos win.radius
  have proj : 0 < ‖b.ℓ‖ := by
    apply norm_pos_iff.mpr
    intro bad
    have eq := ref.label ref.r (by
      rw [abs_of_pos ref.width]
      linarith only [ref.width])
    rw [stateLabel,bad,ContinuousLinearMap.zero_apply] at eq
    exact ref.width.ne eq
  obtain ⟨B,hB,bound⟩ := test.recovered_gradient hk
  obtain ⟨m,M',hm,hM,scale⟩ :=
    cusp_scale hα hβ ref.positive hd (one_div_pos.mpr proj) hB
  refine ⟨(win.r/2)/L,α/3*(win.r/2)^3,m,M',div_pos hr hL,
    mul_pos ha (pow_pos hr _),hm,hM,?_⟩
  intro t₀ T Tmax ξ r A U₀ field J G P C h g tiny range ok labels shape along rates
  obtain ⟨_,_,_,_,distance⟩ := rates
  intro z zero v x₀ x hx
  let u := z.val ax.k
  let Y := ax.labelLine v z
  let Φ := (g v).φ
  let f := Φ ∘ Y
  have hv : (v : ℝ) ∈ Ico t₀ T := ⟨v.property.1,(lt_min_iff.mp v.property.2).1⟩
  have ht : 0 < T-(v : ℝ) := sub_pos.mpr hv.2
  have time : (v : ℝ) ∈ Icc t₀ (g v).stop := ⟨v.property.1,(ok v).stop.ge⟩
  have extend : Icc (-win.r) win.r ⊆ Icc (-ref.r) ref.r :=
    Icc_subset_Icc (neg_le_neg win.small.le) win.small.le
  have center : f u = x₀ := by
    have here := ax.point_withLabel v z (ax.label_mem z)
    rw [ax.withLabel_self] at here
    exact congrArg Φ here.symm
  have gap : |u| + win.r/2 ≤ win.r := by
    have size : |u| ≤ L*ξ := (shape z zero).2.1
    linarith only [size,(le_div_iff₀ hL).mp tiny]
  have diff (p) (hp : p ∈ Icc (-win.r) win.r) :
      ∃ j : ℝ, HasDerivAt f j p ∧ 0 < j := by
    refine ⟨_,(g v).fiber_position_deriv time z (extend hp),?_⟩
    rw [← ax.point_withLabel v z (extend hp)]
    exact ((g v).eqn v time _).positive
  have low (p) (hp : p ∈ Icc (-win.r) win.r) : α/3*|p-u|^3 ≤ |f p-f u| := by
    have value : f p = Φ (ax.point v (ax.withLabel z p)) :=
      congrArg Φ (ax.point_withLabel v z (extend hp)).symm
    rw [value,center]
    have rest := mul_nonneg (mul_pos ref.positive ht).le (abs_nonneg (p-u))
    exact (le_add_of_nonneg_right rest).trans (distance z zero v p hp).1
  obtain ⟨p,hp,eq⟩ := physical_radius hr ha gap diff low x (by rwa [center])
  let z' := ax.withLabel z p
  have here : ax.point v z' = Y p := ax.point_withLabel v z (extend hp)
  have pos : Φ (ax.point v z') = x := (congrArg Φ here).trans eq
  have read : l (ax.point v z') = p := (congrArg l here).trans (ax.labelLine_coord v z p).2
  have same : graphMap e a l Φ (ax.point v z') = Y x := by
    rw [graphMap,pos,read,here]
    unfold Y Axes.labelLine
    rw [add_assoc,← add_smul]
    congr 2
    ring
  have vt : (v : ℝ) ∈ Icc t₀ (v : ℝ) := ⟨v.property.1,le_rfl⟩
  obtain ⟨root,inv⟩ := labels v v vt z'
  have label : b.ℓ (field (graphMap e a l Φ (ax.point v z')) - U₀) = l (ax.point v z') :=
    root.2.1
  rw [same,read] at label
  have start : b.ℓ (field (Y x₀) - U₀) = u :=
    (labels v v vt z).1.2.1.trans (ax.at_point v z).2
  have changeLabel : b.ℓ (field (Y x) - field (Y x₀)) = p-u := by
    rw [map_sub] at label start ⊢
    linarith only [label,start]
  obtain ⟨lower,upper,_⟩ := (shape z zero).2.2 p hp
  have slow := (along.1 v hv z').1
  have spacing : α*(p-u)^2+ref.c*(T-v) ≤ J v z' := (add_le_add lower le_rfl).trans slow
  have positive : 0 < J v z' :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hα.le (sq_nonneg _)) (mul_pos ref.positive ht)).trans_le
      spacing
  let jet := physicalJet e field (graphMap e a l Φ (ax.point v z'))
  have inverse : J v z' = (b.ℓ (jet.2 a))⁻¹ := inv
  have slope : 0 < b.ℓ (jet.2 a) := inv_pos.mp (positive.trans_eq inverse)
  have mem : recover a y b jet ∈ K :=
    interior_subset (range v v vt z' (Φ (ax.point v z')) root slope)
  have uniform : J v z' * ‖directional e a field (Y x)‖ ≤ B := by
    rw [← same,inverse]
    exact bound a y jet mem slope
  have D := (along.2.choose_spec.2 z').2.1 v
  have dn : 1/‖b.ℓ‖ ≤ (G z'+d*(T-v))*‖directional e a field (Y x)‖ := by
    rw [← same]
    exact D.1
  have dist := distance z zero v p hp
  change α/3*|p-u|^3 + ref.c*(T-v)*|p-u| ≤ |Φ (ax.point v z')-x₀| ∧
    |Φ (ax.point v z')-x₀| ≤ β/3*|p-u|^3 + d*(T-v)*|p-u| ∧ _ at dist
  rw [pos] at dist
  have grad := scale |p-u| (T-v) |x-x₀| ‖directional e a field (Y x)‖
    (abs_nonneg _) ht (abs_nonneg _) (norm_nonneg _) dist.1 dist.2.1
    (by
      rw [sq_abs]
      exact dn.trans (mul_le_mul_of_nonneg_right (add_le_add upper le_rfl) (norm_nonneg _)))
    (by
      rw [sq_abs]
      exact (mul_le_mul_of_nonneg_right spacing (norm_nonneg _)).trans uniform)
  have denom : 0 < T-v+|x-x₀|^((2:ℝ)/3) :=
    add_pos_of_pos_of_nonneg ht (Real.rpow_nonneg (abs_nonneg _) _)
  dsimp only
  rw [changeLabel]
  rw [mul_comm (T-v+|x-x₀|^((2:ℝ)/3))] at grad
  exact ⟨dist.1,dist.2.1,(div_le_iff₀ denom).mpr grad.1,(le_div_iff₀ denom).mpr grad.2⟩

end
end Cusp.StripNorm

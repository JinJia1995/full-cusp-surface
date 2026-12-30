import MHDFourCusp.TiltedChartFlat
import MHDFourCusp.TiltedChartSheet

/-!
# The small fibre from data on the parent pressure chart

Only derivatives on the entrance cell are tested. The transverse loss
is two periods; the remaining 54 powers of ε make the test independent
of the constant in the transverse derivative estimate. No regularity of
the arbitrary extension of a sheet clock outside its rays is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Topology Set
open FullBoundary (Problem Development)
open PressureRows (Chart D db dy)
open Divergence (dt)

variable {P : Problem 2 State} {u : Development P}
  {a b : Strip.Point 2} {q : Chart} {i : Family} {s ε c K A B β : ℝ}

/-- The chord has zero normal component. Both endpoints and the whole
chord may belong to the boundary of the closed pressure cell. -/
theorem transverse_oscillation {f : Point → ℝ}
    (width : ∀ j : Fin 2, b j.succ - a j.succ ≤ 2*Real.pi)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f (atLabel s x))
    (side : ∀ x ∈ Icc a b, ∀ j, |D (dy j) f (atLabel s x)| ≤ A)
    (y z : Icc a b) (same : y.val 0 = z.val 0) :
    |f (atLabel s y) - f (atLabel s z)| ≤ 4*Real.pi*A := by
  let w := y.val - z.val
  have basis : Cartesian.spatial 2 w = ∑ j : Fin 2, w j.succ • dy j := by
    have sum : (∑ j : Fin 3, w j • (Pi.single j 1 : Strip.Point 2)) = w := by
      funext l
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_lhs => rw [← sum,map_sum]
    rw [Fin.sum_univ_succ,show w 0 = 0 from sub_eq_zero.mpr same,zero_smul,map_zero,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,Cartesian.spatial_single]
    rfl
  have len (j : Fin 2) : |w j.succ| ≤ 2*Real.pi := by
    change |y.val j.succ - z.val j.succ| ≤ _
    refine abs_le.mpr ⟨?_,?_⟩ <;>
      linarith only [width j,y.property.1 j.succ,y.property.2 j.succ,
        z.property.1 j.succ,z.property.2 j.succ]
  let γ := fun t : ℝ => z.val + t • w
  have path (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ Icc a b := by
    have hc := convex_Icc (𝕜 := ℝ) a b z.property y.property (sub_nonneg.mpr ht.2)
      ht.1 (sub_add_cancel 1 t)
    rw [sub_smul,one_smul] at hc
    unfold γ w
    rw [smul_sub,← add_sub_assoc,add_sub_right_comm]
    exact hc
  let v := fun t => D (Cartesian.spatial 2 w) f (atLabel s (γ t))
  let g := fun t => f (atLabel s (γ t))
  have der (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (v t) t := by
    have dγ : HasDerivAt (fun t => atLabel s (γ t)) (Cartesian.spatial 2 w) t := by
      simp only [atLabel,γ,map_add,map_smul,← add_assoc]
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (Cartesian.spatial 2 w)).const_add
        (s • dt + Cartesian.spatial 2 z.val)
    exact (hd _ (path t ht)).hasFDerivAt.comp_hasDerivAt t dγ
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope g v zero_lt_one
    (HasDerivAt.continuousOn der) (fun t ht => der t (Ioo_subset_Icc_self ht))
  have bound (j : Fin 2) :
      |w j.succ * D (dy j) f (atLabel s (γ t))| ≤ 2*Real.pi*A := by
    rw [abs_mul]
    exact mul_le_mul (len j) (side _ (path t (Ioo_subset_Icc_self ht)) j) (abs_nonneg _)
      (by positivity)
  have cost : |v t| ≤ 4*Real.pi*A := by
    unfold v D
    rw [basis,Fin.sum_univ_two,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact (abs_add_le _ _).trans ((add_le_add (bound 0) (bound 1)).trans_eq (by ring))
  rw [eq] at cost
  simpa [g,γ,w] using cost

/-- Pull the two uniform estimates back along the amplitude map. The
quantifier over samples comes *after* the choice of ε. -/
theorem transverse_from_samples {I : Type} (e : I → ℝ) (d : I → Fin 2 → ℝ)
    (h : ∀ j, ∃ C > (0:ℝ), ∀ᶠ x in comap e (𝓝[>] (0:ℝ)), ‖(e x^106)⁻¹*d x j‖ ≤ C) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ A : ℝ, 4*Real.pi*A*ε^54 ≤ 1 ∧
      ∀ x, e x = ε → ∀ j, |d x j| ≤ A*ε^106 := by
  choose C hC hc using h
  let A := max (C 0) (C 1)
  have bound (j : Fin 2) : C j ≤ A := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, 4*Real.pi*A*ε^54 < 1 :=
    (show ContinuousAt (fun r : ℝ => 4*Real.pi*A*r^54) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp)
  obtain ⟨S,hS,hs⟩ := eventually_all.mpr hc
  filter_upwards [hS,fee.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε he hf hp
  refine ⟨A,hf.le,?_⟩
  intro x hx j
  have hz : ‖(e x^106)⁻¹*d x j‖ ≤ A :=
    (hs (show e x ∈ S by rw [hx]; exact he) j).trans (bound j)
  have pos : 0 < ε^106 := pow_pos hp _
  rw [hx,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos pos] at hz
  exact (inv_mul_le_iff₀ pos).mp hz |>.trans_eq (mul_comm _ _)

/-- All inputs belong to the original chart; no test on an evolved
flat or tilted sheet occurs here. -/
structure FlatEntrance (u : Development P) (q : Chart) (a b : Strip.Point 2)
    (s : ℝ) (i : Family) (ε c K : ℝ) : Prop where
  smooth : ∀ y : Icc a b, Smooth q (atLabel s y)
  germ : ∀ y : Icc a b, q.u =ᶠ[𝓝 (q.graph (atLabel s y))] u.sol
  floor : ∀ y : Icc a b, c*ε^51 ≤ q.J (atLabel s y)
  osc : ∀ y z : Icc a b, y.val 0 = z.val 0 →
    |q.J (atLabel s y) - q.J (atLabel s z)| ≤ K*ε^52
  rate : ∀ y : Icc a b, |D dt q.J (atLabel s y) + ε*i.k| ≤ K*ε^2

theorem FlatEntrance.of_sides
    (width : ∀ j : Fin 2, b j.succ - a j.succ ≤ 2*Real.pi)
    (fee : 4*Real.pi*A*ε^54 ≤ 1)
    (smooth : ∀ x ∈ Icc a b, Smooth q (atLabel s x))
    (germ : ∀ x ∈ Icc a b, q.u =ᶠ[𝓝 (q.graph (atLabel s x))] u.sol)
    (floor : ∀ x ∈ Icc a b, c*ε^51 ≤ q.J (atLabel s x))
    (side : ∀ x ∈ Icc a b, ∀ j, |D (dy j) q.J (atLabel s x)| ≤ A*ε^106)
    (rate : ∀ x ∈ Icc a b, |D dt q.J (atLabel s x) + ε*i.k| ≤ K*ε^2) :
    FlatEntrance u q a b s i ε c (max 1 K) := by
  refine ⟨fun y => smooth _ y.property,fun y => germ _ y.property,
    fun y => floor _ y.property,?_,fun y => (rate _ y.property).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  intro y z eq
  refine (transverse_oscillation width (fun x hx => ((smooth x hx).valid.J_D db).diff)
    side y z eq).trans ?_
  rw [show 4*Real.pi*(A*ε^106) = (4*Real.pi*A*ε^54)*ε^52 by ring]
  exact mul_le_mul_of_nonneg_right (fee.trans (le_max_left _ _)) (by positivity)

theorem FlatEntrance.restrict {a' b' : Strip.Point 2} (entry : FlatEntrance u q a b s i ε c K)
    (sub : Icc a' b' ⊆ Icc a b) : FlatEntrance u q a' b' s i ε c K :=
  ⟨fun y => entry.smooth ⟨y,sub y.property⟩,fun y => entry.germ ⟨y,sub y.property⟩,
    fun y => entry.floor ⟨y,sub y.property⟩,
    fun y z => entry.osc ⟨y,sub y.property⟩ ⟨z,sub z.property⟩,
    fun y => entry.rate ⟨y,sub y.property⟩⟩

variable (flat : Sheet u q s i ε (fun _ : Icc a b => 1))

/-- The rate cone and jet modulus rule out the zero total derivative
returned by Lean for a nondifferentiable map. -/
private theorem Sheet.diff_zero (he : ε ∈ Ioc 0 1) (hB : flat.B ≤ B)
    (fee : B*(2*ε^50) < clockFactor i*ε) (y : Icc a b) :
    DifferentiableAt ℝ (state flat.q ∘ flat.F) (atLabel 0 y) := by
  obtain ⟨_,_,_,_,v,_,_,diff,err,_⟩ := flat.dynamics
  have e := err 0 ⟨le_rfl,flat.pos⟩ y
  rw [sub_zero] at e
  have hb := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans e) flat.pos
  have dur : flat.T ≤ 2*ε^50 := by
    linarith only [flat.last.duration,pow_pos he.1 50]
  by_contra bad
  have zero : jet [none] (state flat.q ∘ flat.F) (atLabel 0 y) = 0 := by
    change fderiv ℝ (state flat.q ∘ flat.F) (atLabel 0 y) dt = 0
    rw [fderiv_zero_of_not_differentiableAt bad,ContinuousLinearMap.zero_apply]
  rw [zero,sub_zero] at e
  have hv : |(v y).2.1.1| ≤ ‖v y‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (v y).2.1).trans ((norm_fst_le (v y).2).trans (norm_snd_le (v y)))
  exact not_lt_of_ge ((diff.rate y).1.trans ((neg_le_abs _).trans (hv.trans
    (e.trans (mul_le_mul hB dur flat.pos.le (hb.trans hB)))))) fee

theorem Sheet.entry_jet (entry : FlatEntrance u q a b s i ε c K)
    (he : ε ∈ Ioc 0 1) (hB : flat.B ≤ B) (fee : B*(2*ε^50) < clockFactor i*ε)
    (y : Icc a b) :
    flat.history.J 0 y = q.J (atLabel s y) ∧
    (jet [none] (state flat.q ∘ flat.F) (atLabel 0 y)).2.1.1 = D dt q.J (atLabel s y) := by
  have ray := flat.ray y 0 ⟨le_rfl,flat.pos⟩
  simp only [zero_mul,add_zero] at ray
  have eq : flat.q.graph (atLabel s y) = q.graph (atLabel s y) := by
    simp only [Chart.graph,flat.initial]
  have field : flat.q.u =ᶠ[𝓝 (flat.q.graph (atLabel s y))] q.u :=
    ray.2.2.trans (by rw [eq]; exact (entry.germ y).symm)
  have pos := chart_germ_at_meeting (by rw [flat.row]) ray.1 (entry.smooth y) (flat.initial y) field
  have J : flat.q.J =ᶠ[𝓝 (atLabel s y)] q.J :=
    (pos.fderiv (𝕜 := ℝ)).mono fun _ h => DFunLike.congr_fun h db
  constructor
  · change flat.q.J (flat.F (atLabel 0 y)) = _
    rw [flat.clock,zero_mul,add_zero,J.eq_of_nhds]
  have dt₀ : HasDerivAt (fun t => atLabel t y) dt 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const dt).add_const
      (Cartesian.spatial 2 y.val)
  have dt₁ : HasDerivAt (fun t => atLabel (s+t) y) dt 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).const_add s).smul_const dt).add_const
      (Cartesian.spatial 2 y.val)
  have d := (flat.diff_zero he hB fee y).hasFDerivAt.comp_hasDerivAt 0 dt₀
  let j := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
  have h := j.hasFDerivAt.comp_hasDerivAt 0 d
  have diff := ((entry.smooth y).valid.J_D dt).diff
  have d' : HasDerivAt (fun t => q.J (atLabel (s+t) y)) (D dt q.J (atLabel s y)) 0 := by
    have diff' : DifferentiableAt ℝ q.J (atLabel (s+0) y) := by simpa using diff
    simpa only [Function.comp_def,add_zero] using diff'.hasFDerivAt.comp_hasDerivAt 0 dt₁
  refine HasDerivAt.unique (h.congr_of_eventuallyEq ?_) d'
  have tend : Tendsto (fun t => atLabel (s+t) y) (𝓝 0) (𝓝 (atLabel s y)) := by
    simpa only [add_zero] using dt₁.continuousAt.tendsto
  filter_upwards [tend.eventually J] with t ht
  change q.J (atLabel (s+t) y) = flat.q.J (flat.F (atLabel t y))
  rw [flat.clock,mul_one,ht]

theorem Sheet.flat_small_at (entry : FlatEntrance u q a b s i ε c K)
    (hc : 0 < c) (he : ε ∈ Ioc 0 1) (hB : flat.B ≤ B)
    (fee : B*(2*ε^50) < clockFactor i*ε) (hb : flatThreshold i c K B ≤ β) :
    ∃ hi ≥ flat.T, hi < flat.T*(1+ε*β/20) ∧
      ∃ x ∈ Icc (a 0) (b 0), ∀ y : Icc a b, y.val 0 = x →
        flat.G y ≤ clockFactor i*ε/2*(hi-flat.T) := by
  have bound : flatThreshold i c K flat.B ≤ β := by
    refine le_trans ?_ hb
    unfold flatThreshold flatCost
    refine max_le_max le_rfl (div_le_div_of_nonneg_right ?_ (clockFactor_pos i).le)
    linarith only [hB]
  have jet₀ := flat.entry_jet entry he hB fee
  refine Fiber.flat_small_at hc bound he flat.history flat.dynamics (fun _ => rfl) ?_ ?_ ?_
  · intro y
    rw [(jet₀ y).1]
    exact entry.floor y
  · intro y z h
    rw [(jet₀ y).1,(jet₀ z).1]
    exact entry.osc y z h
  · intro y
    rw [(jet₀ y).2]
    exact entry.rate y

theorem Sheet.flat_small (i : Family) (c K B : ℝ) (hc : 0 < c) :
    ∃ b₀ > (0 : ℝ), ∀ β ≥ b₀, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {P : Problem 2 State} {u : Development P} {q : Chart}
      {a b : Strip.Point 2} {s : ℝ} (flat : Sheet u q s i ε (fun _ : Icc a b => 1)),
      FlatEntrance u q a b s i ε c K → flat.B ≤ B →
      ∃ hi ≥ flat.T, hi < flat.T*(1+ε*β/20) ∧
        ∃ x ∈ Icc (a 0) (b 0), ∀ y : Icc a b, y.val 0 = x →
          flat.G y ≤ clockFactor i*ε/2*(hi-flat.T) := by
  refine ⟨flatThreshold i c K B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro β hb
  have small : ∀ᶠ ε : ℝ in 𝓝 (0:ℝ), B*(2*ε^49) < clockFactor i :=
    (show ContinuousAt (fun e : ℝ => B*(2*e^49)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using clockFactor_pos i)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds] with ε he h
  intro P u q a b s flat entry hB
  exact flat.flat_small_at entry hc ⟨he.1,he.2.le⟩ hB
    (by linarith only [mul_lt_mul_of_pos_right h he.1]) hb

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Sheet.flat_small

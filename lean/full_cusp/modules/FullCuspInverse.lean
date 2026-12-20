import FullCuspRank
import FullCuspBridge

/-!
# A smooth extension at a regular point of a terminal cut

A point within the fixed physical corridor need only have a label in
the native chart. The endpoints with labels ±r/4 in that chart straddle
the corridor. Outside the narrower convexity interval the annulus
estimate makes the spacing positive. Inside that interval its sole
possible zero maps to the contact. A local inverse of the reflected
position therefore produces a smooth extension through any other point.
The extension agrees with the solution on the incoming side of this
particular cut. No assertion about its equation beyond the cut is used.
-/
namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

open FullAtlas FullAtlas.Cuts FullBoundary

/-- Finite order version of the scalar level inverse on physical spacetime. -/
private theorem level_section {p : Space 2 → ℝ → ℝ} {a c : ℝ} {x : Space 2}
    (hp : ContDiffAt ℝ 10 (Function.uncurry p) (x,a)) (hd : HasDerivAt (p x) c a)
    (hc : c ≠ 0) (eq : p x a = Cartesian.longitudinal 2 x) :
    ∃ f : Space 2 → ℝ, ContDiffAt ℝ 10 f x ∧ f x = a ∧
      ∀ᶠ z in 𝓝 x, p z (f z) = Cartesian.longitudinal 2 z := by
  let L := fderiv ℝ (Function.uncurry p) (x,a)
  have hn : (1 : WithTop ℕ∞) ≤ 10 := by norm_num
  have hL : HasFDerivAt (Function.uncurry p) L (x,a) := (hp.differentiableAt hn).hasFDerivAt
  have line : HasDerivAt (fun r : ℝ => (x,r)) (0,1) a :=
    (hasDerivAt_const a x).prodMk (hasDerivAt_id' a)
  have deriv : L (0,1) = c := (hL.comp_hasDerivAt a line).unique hd
  obtain ⟨R,hR⟩ := FromGraph.level_linear L (ne_of_eq_of_ne deriv hc)
  let F := fun q : Space 2 × ℝ => (q.1,p q.1 q.2)
  have hF : ContDiffAt ℝ 10 F (x,a) := contDiffAt_fst.prodMk hp
  have dF : HasFDerivAt F (R : (Space 2 × ℝ) →L[ℝ] (Space 2 × ℝ)) (x,a) := by
    rw [hR]
    exact (ContinuousLinearMap.fst ℝ (Space 2) ℝ).hasFDerivAt.prodMk hL
  let H := hF.localInverse (f' := R) dF hn
  let point := fun z => (z,Cartesian.longitudinal 2 z)
  have he : F (x,a) = point x := Prod.ext rfl eq
  have hH : ContDiffAt ℝ 10 H (point x) := he ▸ hF.to_localInverse (f' := R) dF hn
  have h₀ : H (point x) = (x,a) := he ▸ hF.localInverse_apply_image (f' := R) dF hn
  have inv : ∀ᶠ w in 𝓝 (point x), F (H w) = w := by
    rw [← he]
    exact (hF.hasStrictFDerivAt' dF hn).eventually_right_inverse
  have reg : ContDiff ℝ 10 point := contDiff_id.prodMk (Cartesian.longitudinal 2).contDiff
  refine ⟨fun z => (H (point z)).2,(hH.comp x reg.contDiffAt).snd,congrArg Prod.snd h₀,?_⟩
  filter_upwards [(reg.continuous.tendsto x).eventually inv] with z hz
  have hx : (H (point z)).1 = z := congrArg Prod.fst hz
  have hy : p (H (point z)).1 (H (point z)).2 = Cartesian.longitudinal 2 z :=
    congrArg Prod.snd hz
  rwa [hx] at hy

namespace Cut
variable (c : Cut b J i) (m : c.graph.Graph)

theorem roof_label (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (x : ℝ) (y : Plane)
    (near : |x-g.ref.track (Plane.T w x₀) 0| ≤ 9*b.d/4) :
    ∃ a ∈ Ioo (-g.ref.r) g.ref.r, c.P m 0 (c.H y) y a = x := by
  have hr := g.ref.width
  have hd := b.depth
  have hS : c.S ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ) := ⟨c.graph.hts.le,c.graph.htb⟩
  have hl : -(g.ref.r/4) ∈ Icc (-g.ref.r) g.ref.r := ⟨by linarith,by linarith⟩
  have hu : g.ref.r/4 ∈ Icc (-g.ref.r) g.ref.r := ⟨by linarith,by linarith⟩
  have high : baseTime w x₀ τ ≤ c.H y := by linarith [(c.frame_time hτ hT narrow y).1]
  have δ₀ : δ ≤ 1/12 := by apply le_of_mul_le_mul_left _ (hτ.trans hT); linarith
  have close (a : ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
      |c.P m 0 (c.H y) y a-g.ref.track c.S a| ≤ b.d/2 := by
    have cmp := (c.position_error m hτ hT narrow y _ (right_mem_Icc.mpr high) a ha).trans
      c.graph.close
    have pos : c.H y/(1+i.d y) = c.S := mul_div_cancel_right₀ _ (i.positive δ₀ y).ne'
    rwa [pos] at cmp
  have sep := c.graph.sep _ hS
  have low : c.P m 0 (c.H y) y (-(g.ref.r/4)) ≤ x := by
    linarith only [hd,sep.1,(abs_le.mp (close _ hl)).2,(abs_le.mp near).1]
  have up : x ≤ c.P m 0 (c.H y) y (g.ref.r/4) := by
    linarith only [hd,sep.2,(abs_le.mp (close _ hu)).1,(abs_le.mp near).2]
  have ct : Continuous (c.P m 0 (c.H y) y) :=
    (c.pcontinuous m δ₀ 0 (by decide)).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc
    (by linarith : -(g.ref.r/4) ≤ g.ref.r/4) ct.continuousOn ⟨low,up⟩
  exact ⟨a,⟨by linarith [ha.1],by linarith [ha.2]⟩,eq⟩


set_option maxHeartbeats 900000 in
theorem inverse_section (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (x : ℝ) (y : Plane) (a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r)
    (eq : c.P m 0 (c.H y) y a = x) (nondeg : 0 < c.P m 1 (c.H y) y a) :
    ∃ V : Space 2 → E, ContDiffAt ℝ 10 V (event (c.H y) x y) ∧
      ∀ᶠ q in 𝓝 (event (c.H y) x y), q ∈ below c.H → V q = c.U q := by
  let p := event (c.H y) x y
  let κ := fun (q : Space 2) (z : ℝ) => (time 2 q, FullCurrent.transverse q, z)
  have he : ∀ z, κ p z = (c.H y,y,z) := by
    intro z
    exact Prod.ext (time_event _ _ _) (Prod.ext (transverse_event _ _ _) rfl)
  have ht : baseTime w x₀ τ < c.H y := by linarith [(c.frame_time hτ hT narrow y).1]
  have ht' := right_mem_Icc.mpr ht.le
  obtain ⟨_,_,test⟩ := b.graph_bound hτ hT
  have smooth := (test c m narrow y _ ht' a ha).1.of_le (by exact_mod_cast (by decide : (10:ℕ) ≤ 12) : (10:WithTop ℕ∞) ≤ 12)
  let f := fun q z => c.Pphys m (κ q z)
  have cP : ContDiffAt ℝ 10 (c.Pphys m) (κ p a) := by
    rw [he]
    exact smooth.snd
  have cQ : ContDiffAt ℝ 10 (c.Qphys m) (κ p a) := by
    rw [he]
    exact (FullShear.Aug.physical (E := E) (W := W)).contDiff.contDiffAt.comp _ smooth.fst.fst
  have reg : ContDiffAt ℝ 10 (Function.uncurry f) (p,a) :=
    cP.comp (f := Function.uncurry κ) (p,a) (((time 2).contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk
      ((FullCurrent.transverse.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
  have point : f p = c.P m 0 (c.H y) y := by
    ext z
    unfold f
    rw [he]
    exact c.Pphys_eq m hτ hT narrow y _ ht' z
  have ax : HasDerivAt (f p) (c.P m 1 (c.H y) y a) a := by
    rw [point]
    exact c.pjet m 0 (by decide) y _ a ha
  have root : f p a = Cartesian.longitudinal 2 p := by
    rw [point,eq]
    exact (long_event _ _ _).symm
  obtain ⟨A,hA,h₀,hf⟩ := level_section reg ax nondeg.ne' root
  let V := fun q => c.Qphys m (κ q (A q))
  refine ⟨V,?_,?_⟩
  · rw [← h₀] at cQ
    exact cQ.comp (f := fun q => κ q (A q)) p ((time 2).contDiff.contDiffAt.prodMk
      (FullCurrent.transverse.contDiff.contDiffAt.prodMk hA))
  have time_in : baseTime w x₀ τ < time 2 p := ht.trans_eq (time_event _ _ _).symm
  filter_upwards [hf,((time 2).continuous.tendsto p).eventually (lt_mem_nhds time_in)] with q inv good
  intro hq
  have hq' : time 2 q ∈ Ico (baseTime w x₀ τ) (c.H (FullAtlas.transverse q)) :=
    ⟨le_of_lt good,hq.2⟩
  let w' := FullAtlas.transverse q
  have eq' : c.P m 0 (time 2 q) w' (A q) = Cartesian.longitudinal 2 q :=
    (c.Pphys_eq m hτ hT narrow w' _ (Ico_subset_Icc_self hq') _).symm.trans inv
  have desired := c.actual m w' _ (c.in_native_time hτ hT narrow w' _ hq') (A q)
  rw [eq'] at desired
  unfold w' at desired
  rw [event_coordinates] at desired
  exact (c.Qphys_eq m hτ hT narrow w' _ (Ico_subset_Icc_self hq') _).trans desired.symm

theorem roof_value {V : Space 2 → E} {x : ℝ} {y : Plane}
    (ht : 0 < c.H y) (reg : ContinuousAt V (event (c.H y) x y))
    (agree : ∀ᶠ q in 𝓝 (event (c.H y) x y), q ∈ below c.H → V q = c.U q) :
    V (event (c.H y) x y) ∈ b.K := by
  have lim : Tendsto (fun t => event t x y) (𝓝[<] (c.H y)) (𝓝 (event (c.H y) x y)) :=
    (continuous_event continuous_id continuous_const continuous_const).continuousAt.continuousWithinAt
  apply b.compact.isClosed.mem_of_tendsto (reg.tendsto.comp lim)
  filter_upwards [Ioo_mem_nhdsLT ht,lim.eventually agree] with t htime he
  have dom : event t x y ∈ below c.H := by
    simp only [below,mem_setOf_eq,time_event,transverse_event]
    exact ⟨htime.1.le,htime.2⟩
  rw [Function.comp_apply,he dom]
  exact c.asClassical.safe dom

end Cut


variable {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
  {k : Cuts (Parameter δ) 2 E}

theorem Matches.regular_spacing (M : Matches b c m k.toSeparate) (hτ : 0 < τ)
    (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (tight : τ ≤ g.shapeTol) (small : ∀ i : Parameter δ, b.ξ J i ≤ min τ 1)
    (h : k.Covered) (x : ℝ) (y : Plane)
    (regular : x ≠ (chart h).location y) (a : ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r)
    (eq : (c (pick h y)).P (m (pick h y)) 0 ((c (pick h y)).H y) y a = x) :
    0 < (c (pick h y)).P (m (pick h y)) 1 ((c (pick h y)).H y) y a := by
  let i := pick h y
  by_cases inside : |a| < g.win.r
  · have mem : a ∈ Icc (-k.R) k.R := by rw [M.rad]; exact abs_le.mp inside.le
    have tc : T h y ∈ Icc k.b (T h y) := ⟨(k.high' i y).le,le_rfl⟩
    have id (j : ℕ) : (chart h).P j (T h y) y a = (c i).P (m i) j ((c i).H y) y a := by
      change Cuts.pos h j (T h y) y a = _
      rw [pos_eq h j y _ tc a mem,M.pos]
      have top : T h y = (c i).H y := by change k.H i y = _;rw [M.top]
      rw [top]
    rw [← id 1]
    refine ((chart h).nonnegative y a mem).lt_of_ne ?_
    intro zero
    have ha' := (chart h).unique y a mem zero.symm
    exact regular (eq.symm.trans ((id 0).symm.trans (congrArg ((chart h).P 0 (T h y) y) ha')))
  · have time : baseTime w x₀ τ ≤ (c i).H y := by
      linarith [((c i).frame_time hτ hT narrow y).1]
    exact (margin_pos g).trans_le ((c i).annulus (m i) hτ hT narrow tight (small i)
      y _ (right_mem_Icc.mpr time) a (Ioo_subset_Icc_self ha)
      ((half_le_self g.win.radius.le).trans (le_of_not_gt inside)))

theorem Matches.inverse_patch (M : Matches b c m k.toSeparate) (hτ : 0 < τ)
    (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (tight : τ ≤ g.shapeTol) (small : ∀ i : Parameter δ, b.ξ J i ≤ min τ 1)
    (h : k.Covered) (x : ℝ) (y : Plane)
    (near : |x-g.ref.track (Plane.T w x₀) 0| ≤ 9*b.d/4)
    (regular : x ≠ (chart h).location y) :
    ∃ V : Space 2 → E, ContDiffAt ℝ 10 V (event (T h y) x y) ∧
      V (event (T h y) x y) ∈ Ω ∧
      ∀ᶠ q in 𝓝 (event (T h y) x y), q ∈ below (k.H (pick h y)) → V q = Cuts.field h q := by
  let i := pick h y
  obtain ⟨a,ha,eq⟩ := (c i).roof_label (m i) hτ hT narrow x y near
  have pos := M.regular_spacing hτ hT narrow tight small h x y regular a ha eq
  obtain ⟨V,reg,law⟩ := (c i).inverse_section (m i) hτ hT narrow x y a ha eq pos
  have htop : k.H i = (c i).H := by rw [M.top]
  have upper : T h y = (c i).H y := congrFun htop y
  have good := b.inside ((c i).roof_value (k.start.trans ((k.high' i y).trans_eq upper))
    reg.continuousAt law)
  rw [upper]
  refine ⟨V,reg,good,?_⟩
  filter_upwards [law] with q hq
  intro dom
  rw [field_eq h i q dom,M.field]
  rw [← htop] at hq
  exact hq dom

end
end Cusp.FullClock

#print axioms Cusp.FullClock.Matches.inverse_patch

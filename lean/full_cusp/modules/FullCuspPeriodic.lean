import FullCuspMixedStrong
import FullCuspAtlas
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Unfolding the period cell of a three-dimensional mixed graph

Periodic smooth approximations give uniform convergence beyond the
paired faces. The representative is used only for evaluating the limit.
It never needs to be differentiated.
-/
namespace Cusp.FullMixed
open Set Filter Cartesian SimpleWave Strip Chain StripNorm
open scoped Topology ContDiff
noncomputable section

abbrev Coord := ℝ × (Fin 2 → ℝ) × ℝ

def dir : Cartesian.Index 2 → Coord
  | none => (1,0,0)
  | some j => Fin.cases (0,0,1) (fun i => (0,Pi.single i 1,0)) j

variable {R : ℝ} {period : Fin 2 → ℝ}

def rep (hp : ∀ i, 0 < period i) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => toIcoMod (hp i) 0 (y i)

theorem rep_mem (hp : ∀ i, 0 < period i) (y : Fin 2 → ℝ) (i : Fin 2) :
    rep hp y i ∈ Ico 0 (period i) := toIcoMod_mem_Ico' (hp i) (y i)

def cell (hR : 0 < R) (hp : ∀ i, 0 < period i) (y : Fin 2 → ℝ) (a : ℝ) :
    Icc (lower R) (upper R period) := by
  let b := max (-R) (min a R)
  have hb : b ∈ Icc (-R) R := ⟨le_max_left _ _,max_le (neg_le_self hR.le) (min_le_right _ _)⟩
  refine ⟨Fin.cons b (rep hp y),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hb.1
    | succ i => simpa [lower] using (rep_mem hp y i).1
  · intro i
    cases i using Fin.cases with
    | zero => exact hb.2
    | succ i => simpa [upper] using (rep_mem hp y i).2.le

theorem cell_label (hR : 0 < R) (hp : ∀ i, 0 < period i) (y : Fin 2 → ℝ)
    (a : ℝ) (ha : a ∈ Icc (-R) R) : (cell hR hp y a).val 0 = a := by
  change max (-R) (min a R) = a
  rw [min_eq_left ha.2,max_eq_right ha.1]

theorem cell_y (hR : 0 < R) (hp : ∀ i, 0 < period i) (y : Fin 2 → ℝ)
    (a : ℝ) (i : Fin 2) : (cell hR hp y a).val i.succ = rep hp y i := by
  simp [cell]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {ℓ : E →L[ℝ] ℝ}
  {g : Branch.GraphSetup A D Ω f w x₀ ℓ} {hp : ∀ i, 0 < period i}
  {N : ℕ} {τ ξ ρ d Dext T : ℝ} {outer : Set E} {V : Space 2 → E}
  {G : Branch.GraphApproximation g hp N τ ξ ρ d Dext outer T V}

def liftJet (J : G.Graph) (w : List (Cartesian.Index 2)) (x : Coord) :=
  J.jet w x.1 (cell g.ref.width hp x.2.1 x.2.2)


def point (x : Coord) := FullAtlas.event x.1 x.2.2 x.2.1

@[simp] theorem point_time (x : Coord) : point x none = x.1 := FullAtlas.time_event _ _ _
@[simp] theorem point_label (x : Coord) : point x (some 0) = x.2.2 :=
  FullAtlas.long_event _ _ _
@[simp] theorem point_y (x : Coord) (i : Fin 2) :
    point x (some i.succ) = x.2.1 i :=
  congrFun (FullAtlas.transverse_event _ _ _) i

def pointL : Coord →L[ℝ] Space 2 :=
  ContinuousLinearMap.pi (φ := fun _ : Cartesian.Index 2 => ℝ) (fun
    | none => ContinuousLinearMap.fst ℝ ℝ _
    | some j => Fin.cases
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
      (fun i => (ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) j)

theorem pointL_eq (x : Coord) : pointL x = point x := by
  ext j
  cases j with
  | none => rw [point_time]; rfl
  | some j =>
    cases j using Fin.cases with
    | zero => rw [point_label]; rfl
    | succ j => rw [point_y]; rfl

theorem point_dir (i : Cartesian.Index 2) : pointL (dir i) = e i := by
  rw [pointL_eq]
  ext j
  cases i with
  | none =>
    cases j with
    | none => simp [dir,e]
    | some j => cases j using Fin.cases <;> simp [dir,e]
  | some i =>
    cases i using Fin.cases with
    | zero =>
      cases j with
      | none => simp [dir,e]
      | some j => cases j using Fin.cases <;> simp [dir,e]
    | succ i =>
      cases j with
      | none => simp [dir,e]
      | some j =>
        cases j using Fin.cases with
        | zero => simp [dir,e]
        | succ j =>
          by_cases h : j = i
          · subst j; simp [dir,e]
          · have hj : some j.succ ≠ some i.succ := fun e => h (Fin.succ_injective _ (Option.some.inj e))
            simp [dir,e,Pi.single_eq_of_ne h,Pi.single_eq_of_ne hj]

theorem reduce_period (hp : ∀ i, 0 < period i) {B : Type*} (f : Space 2 → B)
    (per : ∀ j, Function.Periodic f (period j • e (some j.succ)))
    (u x : ℝ) (y : Fin 2 → ℝ) :
    f (FullAtlas.event u x (rep hp y)) = f (FullAtlas.event u x y) := by
  let n := fun i => toIcoDiv (hp i) 0 (y i)
  let V := fun i => n i • (period i • e (some i.succ))
  have shift : point (u,rep hp y,x) = point (u,y,x) - V 0 - V 1 := by
    ext j
    cases j with
    | none => simp [V,e]
    | some j =>
      cases j using Fin.cases with
      | zero => simp [V,e]
      | succ j =>
        simp only [Pi.sub_apply,point_y]
        fin_cases j <;> norm_num [V,e,rep,n,toIcoMod,Pi.single_apply,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 1 by decide] <;> ring
  change f (point (u,rep hp y,x)) = f (point (u,y,x))
  rw [shift,((per 1).zsmul (n 1)).sub_eq,((per 0).zsmul (n 0)).sub_eq]

theorem cell_eq (hR : 0 < R) (hp : ∀ i, 0 < period i) (u : ℝ) (y : Fin 2 → ℝ)
    (a : ℝ) :
    (axes hR period hp).point u (cell hR hp y a) =
      point (u,rep hp y,max (-R) (min a R)) := by
  ext j
  cases j with
  | none => simp [Axes.point,Axes.origin,e]
  | some j =>
    cases j using Fin.cases with
    | zero => simp [Axes.point,Axes.origin,e,cell]
    | succ i => simp [Axes.point,Axes.origin,e,cell_y]

theorem periodic_event (hR : 0 < R) (hp : ∀ i, 0 < period i) {B : Type*} (f : Space 2 → B)
    (per : ∀ j, Function.Periodic f (period j • e (some j.succ))) (u : ℝ)
    (y : Fin 2 → ℝ) (a : ℝ) (ha : a ∈ Icc (-R) R) :
    f (FullAtlas.event u a y) = f ((axes hR period hp).point u (cell hR hp y a)) := by
  rw [cell_eq,min_eq_left ha.2,max_eq_right ha.1]
  exact (reduce_period hp f per u a y).symm

theorem periodic_lift (hR : 0 < R) (hp : ∀ i, 0 < period i) {B : Type*} (f : Space 2 → B)
    (per : ∀ j, Function.Periodic f (period j • e (some j.succ)))
    (u x : ℝ) (y : Fin 2 → ℝ) (a : ℝ) :
    f ((axes hR period hp).labelLine u (cell hR hp y a) x) = f (FullAtlas.event u x y) := by
  have eq : (axes hR period hp).labelLine u (cell hR hp y a) x =
      point (u,rep hp y,x) := by
    rw [Axes.labelLine,cell_eq]
    ext j
    cases j with
    | none => simp [e]
    | some j =>
      cases j using Fin.cases with
      | zero => simp [e,cell,Cartesian.longitudinal]
      | succ i => simp [e]
  rw [eq]
  exact reduce_period hp f per u x y

variable (J : G.Graph) {α : List (Cartesian.Index 2)} {t a : ℝ}

theorem liftJet_periodic (α : List (Cartesian.Index 2)) (t a : ℝ) (i : Fin 2) :
    Function.Periodic (fun y => liftJet J α (t,y,a)) (period i • (Pi.single i 1 : Fin 2 → ℝ)) := by
  intro y
  have h : rep hp (y+period i • (Pi.single i 1 : Fin 2 → ℝ)) = rep hp y := by
    ext j
    by_cases he : j = i
    · subst j; simp [rep,toIcoMod_add_right]
    · simp [rep,Pi.single_eq_of_ne he]
  simp [liftJet,cell,h]

def smoothLift (i : ℕ) :=
  Classical.choose ((J.prefixes (J.family.sub i)).periodic inferInstance)

theorem smoothLift_smooth (i : ℕ) : ContDiff ℝ ∞ (smoothLift J i) :=
  (Classical.choose_spec ((J.prefixes (J.family.sub i)).periodic inferInstance)).1

theorem smoothLift_per (i : ℕ) (α : List (Cartesian.Index 2)) (j : Fin 2) :
    Function.Periodic (mixed e α (smoothLift J i)) (period j • e (some j.succ)) := by
  rw [← axes_period g.ref.width period hp]
  exact Reg.level_periodic_word
    ((Classical.choose_spec ((J.prefixes (J.family.sub i)).periodic inferInstance)).2.1 j) e α

theorem smoothLift_at (i : ℕ) (α : List (Cartesian.Index 2))
    (u : ℝ) (hu : u ∈ Icc (Plane.T w x₀-τ) (J.p (J.family.sub i)))
    (z : Icc (lower g.ref.r) (upper g.ref.r period)) :
    let x := (axes g.ref.width period hp).point u z
    mixed e α (smoothLift J i) x =
      mixed e α (J.W (J.family.sub i)) x +
      mixed e α (background g.ref (time 2) (Cartesian.longitudinal 2)) x := by
  intro x
  have he := (Classical.choose_spec ((J.prefixes (J.family.sub i)).periodic
    inferInstance)).2.2 u hu z
  exact (Germ.mixed_eventuallyEq e α he).eq_of_nhds.trans
    (Reg.mixed_add_local e α (J.family.smooth _).contDiffAt J.reference.contDiffAt)

theorem cell_limit (hw : α.length ≤ 12) (ht : t ∈ Icc (Plane.T w x₀-τ) T)
    (z : Icc (lower g.ref.r) (upper g.ref.r period)) :
    Tendsto (fun i => mixed e α (smoothLift J i)
      ((axes g.ref.width period hp).point (J.stop t i) z)) atTop (𝓝 (J.jet α t z)) := by
  apply (J.tends_sample hw ht z).congr'
  exact Eventually.of_forall fun i => (smoothLift_at J i α _ (J.stop_mem ht i) z).symm

theorem liftJet_cell (hw : α.length ≤ 12) (ht : t ∈ Icc (Plane.T w x₀-τ) T)
    (z : Icc (lower g.ref.r) (upper g.ref.r period)) :
    liftJet J α (t,(fun i => z.val i.succ),z.val 0) = J.jet α t z := by
  let y := fun i : Fin 2 => z.val i.succ
  have ha : z.val 0 ∈ Icc (-g.ref.r) g.ref.r := ⟨z.prop.1 0,z.prop.2 0⟩
  have h (u : ℝ) : (axes g.ref.width period hp).point u z = point (u,y,z.val 0) := by
    ext j
    cases j with
    | none => simp [Axes.point,Axes.origin,e]
    | some j => cases j using Fin.cases <;> simp [Axes.point,Axes.origin,e,y]
  apply tendsto_nhds_unique_of_eventuallyEq
    (cell_limit J hw ht (cell g.ref.width hp y (z.val 0))) (cell_limit J hw ht z)
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [h]
  exact (periodic_event g.ref.width hp _ (smoothLift_per J i α) _ y _ ha).symm


abbrev slab (s T : ℝ) : Set Coord := {x | x.1 ∈ Icc s T}

/-- Uniform convergence on all transverse translates, with arbitrary labels
clamped into the original closed interval. -/
theorem frozen_uniform (hw : α.length ≤ 12) :
    TendstoUniformlyOn (fun i (x : Coord) => mixed e α (smoothLift J i)
      (point (J.stop x.1 i,x.2.1,max (-g.ref.r) (min x.2.2 g.ref.r))))
      (liftJet J α) atTop (slab (Plane.T w x₀-τ) T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε' := half_pos hε
  obtain ⟨δ,hδ,unif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (J.continuous hw)) (ε/2) hε'
  have hp' := J.family.finish.comp J.family.mono.tendsto_atTop
  filter_upwards [Metric.tendstoUniformly_iff.mp (J.family.limit _ hw) _ hε',
    Metric.tendsto_nhds.mp hp' δ hδ] with i hi hq x hx
  let z := cell g.ref.width hp x.2.1 x.2.2
  have ht : x.1 ∈ Icc (Plane.T w x₀-τ) T := hx
  have hl := J.stop_mem ht i
  have hu : J.stop x.1 i ∈ Icc (Plane.T w x₀-τ) T :=
    ⟨hl.1,(min_le_left _ _).trans ht.2⟩
  have hdist : dist x.1 (J.stop x.1 i) < δ := by
    change dist (J.p (J.family.sub i)) T < δ at hq
    rw [MixedGraph.stop]
    rcases le_total x.1 (J.p (J.family.sub i)) with h|h
    · rwa [min_eq_left h,dist_self]
    rw [min_eq_right h,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h.trans ht.2))] at hq
    exact lt_of_le_of_lt (sub_le_sub_right ht.2 _) hq
  have h₁ := unif (a := (⟨x.1,ht⟩,z)) (b := (⟨_,hu⟩,z))
    (by rw [Prod.dist_eq]; exact max_lt hdist (by simpa using hδ))
  have h₂ := hi (⟨_,hu⟩,z)
  dsimp only at h₂
  rw [min_eq_left hl.2] at h₂
  have eq : mixed e α (smoothLift J i)
      ((axes g.ref.width period hp).point (J.stop x.1 i) z) =
      mixed e α (smoothLift J i) (point (J.stop x.1 i,x.2.1,max (-g.ref.r) (min x.2.2 g.ref.r))) := by
    dsimp only [z]
    rw [cell_eq]
    exact reduce_period hp _ (smoothLift_per J i α) _ _ _
  rw [← eq]
  apply (dist_triangle _ (J.jet α (J.stop x.1 i) z) _).trans_lt
  refine (add_lt_add h₁ ?_).trans_eq (add_halves ε)
  rw [smoothLift_at J i α _ hl z,MixedGraph.jet,dist_add_right]
  exact h₂

theorem continuous_point : Continuous point := by
  rw [show point = ⇑pointL from funext fun x => (pointL_eq x).symm]
  exact pointL.continuous

theorem liftJet_continuous (hw : α.length ≤ 12) :
    ContinuousOn (liftJet J α) (slab (Plane.T w x₀-τ) T) := by
  apply (frozen_uniform J hw).continuousOn
  apply Eventually.of_forall
  intro i
  apply Continuous.continuousOn
  apply (Composition.smooth e α (smoothLift_smooth J i)).continuous.comp
  apply continuous_point.comp
  unfold MixedGraph.stop
  fun_prop

theorem frozen_slice (hw : α.length ≤ 12) (ht : t ∈ Icc (Plane.T w x₀-τ) T)
    {I : Set ℝ} {y : ℝ → (Fin 2 → ℝ)} {b : ℝ → ℝ}
    (hb : ∀ r ∈ I, b r ∈ Icc (-g.ref.r) g.ref.r) :
    TendstoUniformlyOn (fun i r => mixed e α (smoothLift J i)
      (point (J.stop t i,y r,b r)))
      (fun r => liftJet J α (t,y r,b r)) atTop I := by
  have h := (frozen_uniform J hw).comp (fun r => (t,y r,b r))
  apply (h.mono (show I ⊆ _ from fun _ _ => ht)).congr
  refine Eventually.of_forall fun i r hr => ?_
  dsimp only [Function.comp_apply]
  rw [min_eq_left (hb r hr).2,max_eq_right (hb r hr).1]

theorem liftJet_label (hw : α.length < 12) (ht : t ∈ Icc (Plane.T w x₀-τ) T)
    (y : Fin 2 → ℝ) (ha : a ∈ Ioo (-g.ref.r) g.ref.r) :
    HasDerivAt (fun r => liftJet J α (t,y,r)) (liftJet J (some 0::α) (t,y,a)) a := by
  have hb (r : ℝ) (hr : r ∈ Ioo (-g.ref.r) g.ref.r) : r ∈ Icc (-g.ref.r) g.ref.r :=
    Ioo_subset_Icc_self hr
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    (frozen_slice J (α := some 0::α) hw ht (y := fun _ => y) (b := id) hb) _
    (fun r hr => (frozen_slice J hw.le ht (y := fun _ => y) (b := id) hb).tendsto_at hr) ha
  refine Eventually.of_forall fun i r _ => along e (smoothLift_smooth J i) α (some 0) ?_
  have hd := pointL.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r (J.stop t i)).prodMk ((hasDerivAt_const r y).prodMk (hasDerivAt_id' r)))
  rw [← point_dir]
  simpa only [Function.comp_def,pointL_eq,dir,Fin.cases_zero,id] using hd

theorem liftJet_transverse (hw : α.length < 12) (ht : t ∈ Icc (Plane.T w x₀-τ) T)
    (y : Fin 2 → ℝ) (ha : a ∈ Icc (-g.ref.r) g.ref.r) (i : Fin 2) :
    HasDerivAt (fun r : ℝ => liftJet J α (t,y + r • (Pi.single i 1 : Fin 2 → ℝ),a))
      (liftJet J (some i.succ::α) (t,y,a)) 0 := by
  let Y := fun r : ℝ => y + r • (Pi.single i 1 : Fin 2 → ℝ)
  have hb (r : ℝ) (_ : r ∈ univ) : a ∈ Icc (-g.ref.r) g.ref.r := ha
  have hzero : Y 0 = y := by simp [Y]
  have h := hasDerivAt_of_tendstoUniformlyOn isOpen_univ
    (frozen_slice J (α := some i.succ::α) hw ht (y := Y) (b := fun _ => a) hb)
    (f := fun n r => mixed e α (smoothLift J n) (point (J.stop t n,Y r,a)))
    (by
      refine Eventually.of_forall fun n r _ => along e (smoothLift_smooth J n) α (some i.succ) ?_
      have hd := pointL.hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_const r (J.stop t n)).prodMk
          ((((hasDerivAt_id' r).smul_const (Pi.single i 1 : Fin 2 → ℝ)).const_add y).prodMk
            (hasDerivAt_const r a)))
      rw [← point_dir]
      simpa only [Function.comp_def,pointL_eq,dir,Fin.cases_succ,one_smul,Y] using hd)
    (fun _ hr => (frozen_slice J hw.le ht (y := Y) (b := fun _ => a) hb).tendsto_at hr)
    (mem_univ (0 : ℝ))
  rw [hzero] at h
  exact h

end
end Cusp.FullMixed

#print axioms Cusp.FullMixed.liftJet_periodic
#print axioms Cusp.FullMixed.liftJet_cell
#print axioms Cusp.FullMixed.liftJet_continuous
#print axioms Cusp.FullMixed.liftJet_label
#print axioms Cusp.FullMixed.liftJet_transverse


import FullCuspTrace

/-!
# Regularity of the time, label and position of contact

The two zero traces determine the derivatives of the time and
the critical label. The diagonal factors are the time derivative
of the spacing and its second label derivative. Their signs allow
division. The trace formula now gives a finite induction in the
number of derivatives. Only first derivatives of the individual
clock heights were used.
-/
namespace Cusp.FullSine
noncomputable section
open Set Filter FullCover FullLeaves FullAtlas FullAtlas.Cuts Chain
open scoped Topology ContDiff
open FullMixed (dir)

def basis (j : Fin 2) : Angles := Pi.single j 1

theorem expand (u : Angles) : u 0 • basis 0 + u 1 • basis 1 = u := by
  ext i
  revert i
  rw [Fin.forall_fin_two]
  norm_num [basis,Pi.single_apply]

theorem expand_linear (L : X →L[ℝ] ℝ) (t a : ℝ) (u : Angles) :
    L (t,u,a) = t*L (dir none) + a*L (dir (some 0)) +
      (u 0 * L (dir (some 1)) + u 1 * L (dir (some 2))) := by
  have eq : (t,u,a) = t • dir none + a • dir (some 0) +
      (u 0 • dir (some 1) + u 1 • dir (some 2)) := by
    have e₀ : dir (some 1) = (0,basis 0,0) := by simpa [basis,ey] using dir_y 0
    have e₁ : dir (some 2) = (0,basis 1,0) := by simpa [basis,ey] using dir_y 1
    simp [e₀,e₁,ea,et,expand]
  rw [eq]
  simp only [map_add,map_smul,smul_eq_mul]

theorem advance {F : Angles → ℝ} {n : ℕ} (df : Differentiable ℝ F)
    (smooth : ∀ u, ContDiff ℝ n (fun y => fderiv ℝ F y u)) :
    ContDiff ℝ (n+1 : ℕ) F := by
  rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
  refine ⟨df,by simp,?_⟩
  let proj (j : Fin 2) : Angles →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have eq : fderiv ℝ F = fun y =>
      fderiv ℝ F y (basis 0) • proj 0 + fderiv ℝ F y (basis 1) • proj 1 := by
    funext y
    ext u
    have h := congrArg (fderiv ℝ F y) (expand u)
    simp only [map_add,map_smul,smul_eq_mul] at h
    simpa only [proj,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul,mul_comm] using h.symm
  rw [eq]
  exact ((smooth _).smul contDiff_const).add ((smooth _).smul contDiff_const)

theorem previous {F : Angles → ℝ} {n : ℕ} (h : ContDiff ℝ (n+1 : ℕ) F) (u : Angles) :
    ContDiff ℝ n (fun y => fderiv ℝ F y u) :=
  (h.fderiv_right (m := n) (by simp)).clm_apply contDiff_const

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} {G : Geometry g} {h : PlaneControl G}
  {f p : ι → X → ℝ} {B C K K' : ℝ} {M n : ℕ}

def horizontal (v : g.Covered) (p : ι → X → ℝ) (α : List Letter) (u y : Angles) :=
  u 0 * tr v p (α++[some 1]) y + u 1 * tr v p (α++[some 2]) y

namespace Tests
variable (d : Tests h f K C) (v : g.Covered) (clock : ∀ i, ContDiff ℝ 1 (g.H i))

include d

theorem common : Common g f :=
  common_pos g (k := 1) (by decide)
    (fun i y t ht a ha => d.eq i y t ht a (Ioo_subset_Icc_self ha))

theorem spacing_trace : tr v f [] = fun _ => 0 := by
  funext y
  let i := pick v y
  have hc : (chart v).center y ∈ Ioo (-g.R) g.R := (chart v).inside y
  change f i (g.H i y,y,(chart v).center y) = _
  rw [d.eq _ _ _ (cap_mem g i y) _ (Ioo_subset_Icc_self hc),← branch_eq v G y]
  exact spacing_zero v G y

theorem label_trace : tr v f [some 0] = fun _ => 0 := by
  funext y
  exact (d.vertical (pick v y) y _ ((chart v).inside y)).trans (center_zero v G y)

theorem time_upper (y : Angles) : tr v f [none] y ≤ -G.a :=
  d.compression (pick v y) y (center_mem v G y)

theorem time_neg (y : Angles) : tr v f [none] y < 0 :=
  (d.time_upper v y).trans_lt (neg_neg_of_pos G.slow)

theorem label_lower (y : Angles) : G.k ≤ tr v f [some 0,some 0] y := by
  let i := pick v y
  let a := (chart v).center y
  have ha : a ∈ Ioo (-g.R) g.R := (chart v).inside y
  have reg := mixed_regular [some 0] (d.control i y _ (cap_mem g i y) a ha).1
    (M := 3) (by decide)
  have line : HasDerivAt (fun x => (g.H i y,y,x)) (dir (some 0)) a :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have der : HasDerivAt (fun x => mixed dir [some 0] (f i) (g.H i y,y,x))
      (tr v f [some 0,some 0] y) a :=
    (reg.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt _ line
  have eq : g.P i 2 (g.H i y) y =ᶠ[𝓝 a]
      (fun x => mixed dir [some 0] (f i) (g.H i y,y,x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
    exact (d.vertical i y x hx).symm
  rw [(der.congr_of_eventuallyEq eq).unique (g.pjet i 2 (by decide) y _ (cap_mem g i y) a ha)]
  exact (G.bend i y _ (cap_mem g i y) a (center_mem v G y)).1

theorem label_pos (y : Angles) : 0 < tr v f [some 0,some 0] y :=
  G.convex.trans_le (d.label_lower v y)

include clock

theorem trace_formula (jets : Jet g p M B) (comm : Common g p) {α : List Letter}
    (hw : α.length < M) (u y : Angles) :
    fderiv ℝ (tr v p α) y u = fderiv ℝ (T v) y u * tr v p (α++[none]) y +
      fderiv ℝ (chart v).center y u * tr v p (α++[some 0]) y + horizontal v p α u y := by
  rw [(d.trace_deriv v clock jets comm hw y).fderiv]
  simp only [horizontal,tr,Embedding.mixed_append]
  exact expand_linear (fderiv ℝ (mixed dir α (p (pick v y))) (endpoint v y))
    (fderiv ℝ (T v) y u) (fderiv ℝ (chart v).center y u) u

theorem time_formula (jets : Jet g f M K') (hm : 1 < M) (u y : Angles) :
    fderiv ℝ (T v) y u = -horizontal v f [] u y / tr v f [none] y := by
  have eq := d.trace_formula v clock jets d.common (α := []) (by simp;omega) u y
  simp only [List.nil_append,d.spacing_trace v,d.label_trace v,mul_zero,add_zero,
    fderiv_const_apply,ContinuousLinearMap.zero_apply] at eq
  apply (eq_div_iff (d.time_neg v y).ne).mpr
  linarith only [eq]

theorem center_formula (jets : Jet g f M K') (hm : 1 < M) (u y : Angles) :
    fderiv ℝ (chart v).center y u =
      -(fderiv ℝ (T v) y u * tr v f [some 0,none] y + horizontal v f [some 0] u y) /
        tr v f [some 0,some 0] y := by
  have eq := d.trace_formula v clock jets d.common (α := [some 0]) hm u y
  simp only [List.cons_append,List.nil_append,d.label_trace v,
    fderiv_const_apply,ContinuousLinearMap.zero_apply] at eq
  apply (eq_div_iff (d.label_pos v y).ne').mpr
  linarith only [eq]

theorem trace_regular (jets : Jet g p M B) (comm : Common g p)
    (hT : ContDiff ℝ n (T v)) (hA : ContDiff ℝ n (chart v).center)
    {α : List Letter} (hw : α.length+n < M) : ContDiff ℝ n (tr v p α) := by
  induction n generalizing α with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (d.trace_diff v clock jets comm (α := α) hw).continuous
  | succ n ih =>
    have ht : ContDiff ℝ n (T v) := hT.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have ha : ContDiff ℝ n (chart v).center := hA.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have sub (i : Letter) : ContDiff ℝ n (tr v p (α++[i])) :=
      ih ht ha (by simp;omega)
    have valid : α.length < M := by omega
    apply advance (d.trace_diff v clock jets comm valid)
    intro u
    simp only [d.trace_formula v clock jets comm valid,horizontal]
    exact (((previous hT u).mul (sub _)).add ((previous hA u).mul (sub _))).add
      ((contDiff_const.mul (sub _)).add (contDiff_const.mul (sub _)))

theorem horizontal_regular (jets : Jet g p M B) (comm : Common g p)
    (hT : ContDiff ℝ n (T v)) (hA : ContDiff ℝ n (chart v).center)
    {α : List Letter} (hw : α.length+1+n < M) (u : Angles) :
    ContDiff ℝ n (horizontal v p α u) := by
  have sub (i : Letter) : ContDiff ℝ n (tr v p (α++[i])) :=
    d.trace_regular v clock jets comm hT hA (by simpa)
  exact (contDiff_const.mul (sub _)).add (contDiff_const.mul (sub _))

theorem pair_regular (jets : Jet g f M K') (hn : n+2 ≤ M) :
    ContDiff ℝ n (T v) ∧ ContDiff ℝ n (chart v).center := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero,contDiff_zero]
    exact ⟨continuous_top v,(chart v).continuous_center⟩
  | succ n ih =>
    obtain ⟨hT,hA⟩ := ih (by omega)
    have hm : 1 < M := by omega
    have t : ContDiff ℝ (n+1 : ℕ) (T v) := by
      apply advance (d.time_diff v clock)
      intro u
      simp only [d.time_formula v clock jets hm]
      have a := d.horizontal_regular v clock jets d.common hT hA (α := []) (by simp;omega) u
      have b := d.trace_regular v clock jets d.common hT hA (α := [none]) (by simp;omega)
      exact a.neg.div b (fun y => (d.time_neg v y).ne)
    refine ⟨t,advance (d.center_diff v clock) ?_⟩
    intro u
    simp only [d.center_formula v clock jets hm]
    have a := d.trace_regular v clock jets d.common hT hA (α := [some 0,none]) (by simp;omega)
    have b := d.horizontal_regular v clock jets d.common hT hA (α := [some 0]) (by simp;omega) u
    have c := d.trace_regular v clock jets d.common hT hA (α := [some 0,some 0]) (by simp;omega)
    exact (((previous t u).mul a).add b).neg.div c (fun y => (d.label_pos v y).ne')

omit d clock in
theorem location_trace (eq : ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ x ∈ Ioo (-g.R) g.R,
      p i (t,y,x) = g.P i 0 t y x) :
    (chart v).location = tr v p [] := by
  funext y
  have a : (chart v).center y ∈ Ioo (-g.R) g.R := (chart v).inside y
  have top : T v y ∈ Icc g.b (T v y) := cap_mem g (pick v y) y
  change pos v 0 (T v y) y ((chart v).center y) = p (pick v y) (T v y,y,(chart v).center y)
  rw [pos_eq v 0 y _ top _ (Ioo_subset_Icc_self a),eq (pick v y) y _ top _ a]

theorem regular {N : ℕ} (jets : Jet g f (N+2) K') (position : Jet g p (N+2) B)
    (eq : ∀ i y, ∀ t ∈ Icc g.b (g.H i y), ∀ x ∈ Ioo (-g.R) g.R,
      p i (t,y,x) = g.P i 0 t y x) :
    ContDiff ℝ N (T v) ∧ ContDiff ℝ N (chart v).center ∧ ContDiff ℝ N (chart v).location := by
  obtain ⟨t,a⟩ := d.pair_regular v clock jets (n := N) le_rfl
  refine ⟨t,a,?_⟩
  rw [location_trace v eq]
  exact d.trace_regular v clock position (common_pos g (by decide) eq) t a (by simp)

end Tests
end
end Cusp.FullSine

#print axioms Cusp.FullSine.Tests.regular

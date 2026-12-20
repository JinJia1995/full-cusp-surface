import FullCuspBaseline

/-!
# The Hessian of the minimum spacing

The last variable is the amplitude label. First use the scalar implicit
function theorem at a stationary label. The first derivative of the
minimum is the horizontal derivative of the original spacing. Taking
one further derivative and eliminating the derivative of the label gives
the Schur complement formula.

No bound on a derivative of the minimizing label is an input.
-/
namespace Cusp.FullSchur
noncomputable section
open Set Filter Cusp.FullLeaves Cusp.FullCover
open scoped Topology ContDiff

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {J : D × ℝ → ℝ} {A : D → ℝ} {x : D}

def vertical (D : Type*) [NormedAddCommGroup D] : D × ℝ := (0,1)

def hor (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] :
    ((D × ℝ) →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ D (D × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ D ℝ)

def Ja (J : D × ℝ → ℝ) (p : D × ℝ) := fderiv ℝ J p (vertical D)

def hess {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℝ) (p : X) :=
  fderiv ℝ (fderiv ℝ f) p

def envelope (J : D × ℝ → ℝ) (A : D → ℝ) (x : D) := J (x,A x)

theorem split (L : (D × ℝ) →L[ℝ] ℝ) (v : D) (w : ℝ) :
    L (v,w) = L (v,0) + w*L (vertical D) := by
  have eq : ((v,w) : D × ℝ) = (v,0) + w • vertical D := by
    simp [vertical]
  rw [eq,map_add,map_smul,smul_eq_mul]

structure Stationary (J : D × ℝ → ℝ) (A : D → ℝ) (x : D) : Prop where
  smooth : ContDiffAt ℝ 2 J (x,A x)
  continuous : ContinuousAt A x
  roots : ∀ᶠ y in 𝓝 x, Ja J (y,A y) = 0
  strict : 0 < hess J (x,A x) (vertical D) (vertical D)

theorem Ja_derivative {p : D × ℝ} (h : ContDiffAt ℝ 2 J p) :
    HasFDerivAt (Ja J) ((ContinuousLinearMap.apply ℝ ℝ (vertical D)).comp (hess J p)) p := by
  have h' : ContDiffAt ℝ 1 (fderiv ℝ J) p := h.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (vertical D)).hasFDerivAt.comp p
    (h'.differentiableAt le_rfl).hasFDerivAt

theorem envelope_derivative (j : DifferentiableAt ℝ J (x,A x))
    (a : DifferentiableAt ℝ A x) (root : Ja J (x,A x) = 0) :
    HasFDerivAt (envelope J A) (hor D (fderiv ℝ J (x,A x))) x := by
  have dg := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk a.hasFDerivAt
  have comp := j.hasFDerivAt.comp x dg
  apply comp.congr_fderiv
  ext v
  change fderiv ℝ J (x,A x) (v,fderiv ℝ A x v) = fderiv ℝ J (x,A x) (v,0)
  unfold Ja at root
  rw [split,root,mul_zero,add_zero]

namespace Stationary

variable [CompleteSpace D] (h : Stationary J A x)
include h

theorem label : ContDiffAt ℝ 1 A x := by
  have smooth : ContDiffAt ℝ 1 (Ja J) (x,A x) :=
    (h.smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have line : HasDerivAt (fun r : ℝ => (x,r)) (vertical D) (A x) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have vert : HasDerivAt (fun r => Ja J (x,r))
      (hess J (x,A x) (vertical D) (vertical D)) (A x) :=
    (Ja_derivative h.smooth).comp_hasDerivAt _ line
  obtain ⟨f,hf,_,near⟩ := implicit_zero (by exact le_rfl) smooth vert h.strict.ne'
    h.roots.self_of_nhds
  have g : ContinuousAt (fun w => (w,A w)) x := continuousAt_id.prodMk h.continuous
  apply hf.congr_of_eventuallyEq
  filter_upwards [h.roots,g.eventually near] with y hy he
  exact (he hy).symm

theorem first : HasFDerivAt (envelope J A) (hor D (fderiv ℝ J (x,A x))) x :=
  envelope_derivative (h.smooth.differentiableAt (by norm_num))
    (h.label.differentiableAt le_rfl) h.roots.self_of_nhds

theorem first_eval (v : D) :
    fderiv ℝ (envelope J A) x v = fderiv ℝ J (x,A x) (v,0) := by
  rw [h.first.fderiv]
  rfl

theorem near_first : fderiv ℝ (envelope J A) =ᶠ[𝓝 x]
    (fun y => hor D (fderiv ℝ J (y,A y))) := by
  have g : ContinuousAt (fun w => (w,A w)) x := continuousAt_id.prodMk h.continuous
  filter_upwards [h.label.eventually (by simp), h.roots,
    g.eventually (h.smooth.eventually (by simp))] with y a r j
  exact (envelope_derivative (j.differentiableAt (by norm_num))
    (a.differentiableAt le_rfl) r).fderiv

theorem second :
    HasFDerivAt (fderiv ℝ (envelope J A))
      ((hor D).comp ((hess J (x,A x)).comp
        ((ContinuousLinearMap.id ℝ D).prod (fderiv ℝ A x)))) x := by
  have d := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (h.label.differentiableAt le_rfl).hasFDerivAt
  have j : DifferentiableAt ℝ (fderiv ℝ J) (x,A x) :=
    (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  exact ((hor D).hasFDerivAt.comp x (j.hasFDerivAt.comp x d)).congr_of_eventuallyEq h.near_first

theorem label_diff (v : D) :
    hess J (x,A x) (v,fderiv ℝ A x v) (vertical D) = 0 := by
  have d := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (h.label.differentiableAt le_rfl).hasFDerivAt
  have root := (Ja_derivative h.smooth).comp x d
  have zero := hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x
  have eq := (root.congr_of_eventuallyEq
    (show (fun _ => (0:ℝ)) =ᶠ[𝓝 x] (fun w => Ja J (w,A w)) from
      h.roots.mono fun _ hy => hy.symm)).unique zero
  exact congrArg (fun L : D →L[ℝ] ℝ => L v) eq

theorem label_formula (v : D) :
    fderiv ℝ A x v =
      -hess J (x,A x) (v,0) (vertical D) / hess J (x,A x) (vertical D) (vertical D) := by
  have eq := h.label_diff v
  change (hess J (x,A x)).flip (vertical D) (v,fderiv ℝ A x v) = 0 at eq
  rw [split] at eq
  apply (eq_div_iff h.strict.ne').mpr
  exact eq_neg_of_add_eq_zero_right eq

theorem formula (v w : D) :
    hess (envelope J A) x v w = hess J (x,A x) (v,0) (w,0) -
      hess J (x,A x) (v,0) (vertical D) * hess J (x,A x) (vertical D) (w,0) /
        hess J (x,A x) (vertical D) (vertical D) := by
  unfold hess
  rw [h.second.fderiv]
  change (hess J (x,A x)).flip (w,0) (v,fderiv ℝ A x v) = _
  rw [split,h.label_formula]
  simp only [ContinuousLinearMap.flip_apply,hess]
  ring

/-- An estimate for one entry, allowing different scales in the two
directions. -/
theorem entry (v w : D) {k u a b : ℝ} (hk : 0 < k)
    (lower : k ≤ hess J (x,A x) (vertical D) (vertical D))
    (main : |hess J (x,A x) (v,0) (w,0)| ≤ u)
    (left : |hess J (x,A x) (v,0) (vertical D)| ≤ a)
    (right : |hess J (x,A x) (vertical D) (w,0)| ≤ b) :
    |hess (envelope J A) x v w| ≤ u + a*b/k := by
  rw [h.formula]
  apply (abs_sub _ _).trans
  apply add_le_add main
  rw [abs_div,abs_mul,abs_of_pos (hk.trans_le lower)]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul left right (abs_nonneg _) ((abs_nonneg _).trans left))
    (hk.trans_le lower).le).trans (div_le_div_of_nonneg_left
      (mul_nonneg ((abs_nonneg _).trans left) ((abs_nonneg _).trans right)) hk lower)

end Stationary

/-! Construct the minimizing label in a neighborhood of the last
slice. No smooth choice of label is needed. -/

variable {r k : ℝ}

def pick (J : D × ℝ → ℝ) (r : ℝ) (x : D) : ℝ := by
  classical
  exact if h : ∃ a, FromGraph.InnerRoot (fun u => Ja J (x,u)) (-r) r 0 a then
    h.choose else 0

def minimum (J : D × ℝ → ℝ) (r : ℝ) : D → ℝ := envelope J (pick J r)

structure ConvexFiber (J : D × ℝ → ℝ) (r k : ℝ) (x : D) : Prop where
  radius : 0 < r
  bending : 0 < k
  edge : Ja J (x,-r) < 0 ∧ 0 < Ja J (x,r)
  smooth : ∀ a ∈ Icc (-r) r, ContDiffAt ℝ 2 J (x,a)
  lower : ∀ a ∈ Icc (-r) r, k ≤ hess J (x,a) (vertical D) (vertical D)

namespace ConvexFiber
variable (h : ConvexFiber J r k x)
include h

theorem first (a : ℝ) (ha : a ∈ Icc (-r) r) :
    HasDerivAt (fun u => J (x,u)) (Ja J (x,a)) a := by
  have line : HasDerivAt (fun u : ℝ => (x,u)) (vertical D) a :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact ((h.smooth a ha).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ line

theorem second (a : ℝ) (ha : a ∈ Icc (-r) r) :
    HasDerivAt (fun u => Ja J (x,u)) (hess J (x,a) (vertical D) (vertical D)) a := by
  have line : HasDerivAt (fun u : ℝ => (x,u)) (vertical D) a :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact (Ja_derivative (h.smooth a ha)).comp_hasDerivAt _ line

theorem spec : FromGraph.InnerRoot (fun u => Ja J (x,u)) (-r) r 0 (pick J r x) := by
  have exists' := FromGraph.branch_root (neg_le_self h.radius.le) h.second
    (fun a ha => h.bending.trans_le (h.lower a ha)) h.edge.1 h.edge.2
  rw [pick,dif_pos exists']
  exact exists'.choose_spec

theorem mem : pick J r x ∈ Icc (-r) r := Ioo_subset_Icc_self h.spec.1
theorem root : Ja J (x,pick J r x) = 0 := h.spec.2.1

end ConvexFiber

theorem stationary_pick (h : ∀ᶠ y in 𝓝 x, ConvexFiber J r k y) :
    Stationary J (pick J r) x := by
  have now := h.self_of_nhds
  refine ⟨now.smooth _ now.mem,?_,h.mono fun _ hy => hy.root,
    now.bending.trans_le (now.lower _ now.mem)⟩
  have cont : ContinuousAt (fun y => Ja J (y,pick J r x)) x :=
    (Ja_derivative (now.smooth _ now.mem)).continuousAt.comp
      (f := fun y => (y,pick J r x)) (x := x) (continuousAt_id.prodMk continuousAt_const)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [h,Metric.tendsto_nhds.mp cont (k*ε) (mul_pos now.bending he)] with y hy small
  rw [Real.dist_eq,now.root,sub_zero] at small
  have bound := FromGraph.branch_lower hy.second hy.lower hy.mem now.mem
  rw [hy.root,zero_sub,abs_neg] at bound
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left (bound.trans_lt small) now.bending.le

open Well

/-- The second derivative estimates on the raw spacing. The two
entries containing only time and label need only be bounded. -/
structure RawBlocks (B : (Space × ℝ) →L[ℝ] (Space × ℝ) →L[ℝ] ℝ) (K ε : ℝ) : Prop where
  tt : |B (axis,0) (axis,0)| ≤ K
  ta : |B (axis,0) (vertical Space)| ≤ K
  atime : |B (vertical Space) (axis,0)| ≤ K
  ty : ∀ d : Z, |B (axis,0) ((0,d),0)| ≤ ε*(|d.1|+|d.2|)
  yt : ∀ d : Z, |B ((0,d),0) (axis,0)| ≤ ε*(|d.1|+|d.2|)
  ay : ∀ d : Z, |B (vertical Space) ((0,d),0)| ≤ ε*(|d.1|+|d.2|)
  ya : ∀ d : Z, |B ((0,d),0) (vertical Space)| ≤ ε*(|d.1|+|d.2|)
  yy : ∀ d : Z, |B ((0,d),0) ((0,d),0)| ≤ ε*(|d.1|+|d.2|)^2

def loss (k K : ℝ) := 1 + K/k

theorem minimum_blocks {J : Space × ℝ → ℝ} {x : Space} {K ε : ℝ}
    (h : ∀ᶠ y in 𝓝 x, ConvexFiber J r k y)
    (he : 0 ≤ ε) (hk : ε ≤ K)
    (bounds : RawBlocks (hess J (x,pick J r x)) K ε) :
    Blocks (hess (minimum J r) x) (K * loss k K) (ε * loss k K) := by
  have h₁ := stationary_pick h
  have now := h.self_of_nhds
  have lower := now.lower _ now.mem
  have pos := now.bending
  unfold minimum loss
  constructor
  · exact (h₁.entry _ _ pos lower bounds.tt bounds.ta bounds.atime).trans_eq (by ring)
  · intro d
    exact (h₁.entry _ _ pos lower (bounds.ty d) bounds.ta (bounds.ay d)).trans_eq (by ring)
  · intro d
    exact (h₁.entry _ _ pos lower (bounds.yt d) (bounds.ya d) bounds.atime).trans_eq (by ring)
  · intro d
    have bound := h₁.entry _ _ pos lower (bounds.yy d) (bounds.ya d) (bounds.ay d)
    refine bound.trans ?_
    have pos' : 0 ≤ |d.1|+|d.2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have cmp := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hk pos') (mul_nonneg he pos')) pos.le
    exact (add_le_add (le_refl _) cmp).trans_eq (by ring)

theorem minimum_jet {J : Space × ℝ → ℝ} {K ε κ s μ η : ℝ} {p : Slope} {z : Z}
    (hκ : 0 < κ) (hs : 0 < s) (hp : ‖p‖ ≤ κ) (hz : inWell z)
    (he : 0 ≤ ε) (hk : ε ≤ K)
    (h : ∀ᶠ y in 𝓝 (point κ s p z), ConvexFiber J r k y)
    (small : 2 * ((K*loss k K)*(9*s*κ)^2 + 2*(ε*loss k K)*(9*s*κ) + ε*loss k K) ≤ η)
    (rate : fderiv ℝ J (point κ s p z,pick J r (point κ s p z)) (axis,0) ≤ -μ)
    (bounds : RawBlocks (hess J (point κ s p z,pick J r (point κ s p z))) K ε) :
    Jet (minimum J r) κ s μ η p z := by
  have h₁ := stationary_pick h
  have pos : 0 ≤ loss k K := add_nonneg zero_le_one
    (div_nonneg (he.trans hk) h.self_of_nhds.bending.le)
  apply Jet.of_blocks hκ hs hp hz (mul_nonneg (he.trans hk) pos) (mul_nonneg he pos)
    small h₁.first.differentiableAt h₁.second.differentiableAt _ (minimum_blocks h he hk bounds)
  exact (h₁.first_eval axis).trans_le rate

end
end Cusp.FullSchur
#print axioms Cusp.FullSchur.Stationary.formula
#print axioms Cusp.FullSchur.minimum_jet

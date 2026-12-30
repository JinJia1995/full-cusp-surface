import BranchInverse

/-!
# Fixed physical walls for a shrinking pressure chart

The old label interval is not enlarged. Its strictly increasing physical
image supplies the interior; two independent spatial derivative budgets
on physical bands supply the short extra segments. The pressure and its
normal derivative are separate functions so they can be instantiated by
the actual Cartesian pressure row and its normal jet.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology

variable {P p : ℝ → ℝ} {L U A B γ δ : ℝ}

/-- The numerical fields of the old restart bracket, independently of
the choice of height and of the amount by which its roof is raised. -/
structure Margin (P p : ℝ → ℝ) (L U A B γ δ : ℝ) : Prop where
  width : L < U
  diff : ∀ x ∈ Icc L U, HasDerivAt P (p x) x
  slope : ∀ x ∈ Icc L U, γ ≤ p x
  leftRoom : P L ≤ A - δ
  rightRoom : B + δ ≤ P U

theorem Margin.derivative (h : Margin P p L U A B γ δ) (x : ℝ) (hx : x ∈ Icc L U) :
    γ ≤ deriv P x := (h.slope x hx).trans_eq (h.diff x hx).deriv.symm

theorem Margin.strict (h : Margin P p L U A B γ δ) (hγ : 0 < γ) :
    StrictMonoOn P (Icc L U) :=
  FromGraph.branch_strict h.diff (fun x hx => hγ.trans_le (h.slope x hx))

theorem Margin.unique (h : Margin P p L U A B γ δ) (hγ : 0 < γ) (hδ : 0 < δ)
    {v : ℝ} (hv : v ∈ Icc A B) : ∃! x, x ∈ Ioo L U ∧ P x = v := by
  obtain ⟨x,hx,he,hu⟩ := FromGraph.branch_root h.width.le h.diff
    (fun z hz => hγ.trans_le (h.slope z hz))
    ((h.leftRoom.trans_lt (sub_lt_self _ hδ)).trans_le hv.1)
    (hv.2.trans_lt ((lt_add_of_pos_right _ hδ).trans_le h.rightRoom))
  exact ⟨x,⟨hx,he⟩,fun y hy => hu y (Ioo_subset_Icc_self hy.1) hy.2⟩

/-- On the restarted graph only the two endpoint errors and the normal
derivative error are needed to keep the roots strictly between the walls. -/
theorem Margin.perturb (h : Margin P p L U A B γ δ) {Q q : ℝ → ℝ}
    (diff : ∀ x ∈ Icc L U, HasDerivAt Q (q x) x)
    (left : |Q L-P L| ≤ δ/2) (right : |Q U-P U| ≤ δ/2)
    (slope : ∀ x ∈ Icc L U, |q x-p x| ≤ γ/2) :
    Margin Q q L U A B (γ/2) (δ/2) := by
  refine ⟨h.width,diff,fun x hx => ?_,?_,?_⟩
  · linarith only [h.slope x hx,(abs_le.mp (slope x hx)).1]
  · linarith only [h.leftRoom,(abs_le.mp left).2]
  · linarith only [h.rightRoom,(abs_le.mp right).1]

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : ℝ → E} {Q : ℝ → Y} {v₀ : E} {κ ε W C : ℝ}

def Limited (f : ℝ → E) (M x : ℝ) : Prop :=
  ∃ d : E, HasDerivAt f d x ∧ ‖d‖ ≤ M

/-- A bound on the normal and transverse pressure derivatives and on
the physical state. The transverse estimate is relative to the normal
one; a large positive normal derivative has no upper price. -/
structure Pencil (V : ℝ → E) (p : ℝ → ℝ) (Q : ℝ → Y) (v₀ : E)
    (γ κ x : ℝ) : Prop where
  slope : γ ≤ p x
  state : dist (V x) v₀ ≤ κ
  ratio : ‖Q x‖ ≤ κ * p x

structure Band (P p : ℝ → ℝ) (V : ℝ → E) (Q : ℝ → Y) (M x : ℝ) : Prop where
  pressure : HasDerivAt P (p x) x
  normal : Limited p M x
  transverse : Limited Q M x
  state : Limited V M x

theorem threshold (C κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 2*C*ε^3 ≤ min (1/4) (κ/8) := by
  have h : ContinuousAt (fun ε : ℝ => 2*C*ε^3) 0 := by fun_prop
  have pos : 0 < min (1/4 : ℝ) (κ/8) := lt_min (by norm_num) (by positivity)
  exact eventually_nhdsWithin_of_eventually_nhds
    ((h.eventually_lt continuousAt_const (by simpa using pos)).mono fun _ hx => hx.le)

/-- A second-jet loss of ε⁻¹⁷ is harmless on a wall segment of
length at most 2 ε²⁰. The estimate works in either orientation. -/
theorem drift {f : ℝ → E} {c x a : ℝ} (he : 0 < ε) (hC : 0 ≤ C) (hw : ε^20 ≤ W)
    (hx : |x-c| ≤ ε^20) (ha : |a-c| ≤ ε^20)
    (budget : ∀ y, |y-c| ≤ W → Limited f (C / ε^17) y) :
    ‖f x - f a‖ ≤ 2*C*ε^3 := by
  have sub (y : ℝ) (hy : |y-c| ≤ ε^20) : y ∈ Icc (c-W) (c+W) := by
    rw [abs_le] at hy
    exact ⟨by linarith only [hy.1,hw],by linarith only [hy.2,hw]⟩
  have ok (y : ℝ) (hy : y ∈ Icc (c-W) (c+W)) :
      DifferentiableAt ℝ f y ∧ ‖deriv f y‖ ≤ C / ε^17 := by
    obtain ⟨d,hd,hle⟩ := budget y (abs_le.mpr
      ⟨by linarith only [hy.1],by linarith only [hy.2]⟩)
    exact ⟨hd.differentiableAt,by rwa [hd.deriv]⟩
  have h := (convex_Icc (𝕜 := ℝ) (c-W) (c+W)).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (ok y hy).1) (fun y hy => (ok y hy).2) (sub a ha) (sub x hx)
  have len : ‖x-a‖ ≤ 2*ε^20 := by
    rw [Real.norm_eq_abs]
    exact (abs_sub_le x c a).trans (by rw [abs_sub_comm c a]; linarith only [hx,ha])
  refine h.trans ((mul_le_mul_of_nonneg_left len (by positivity : 0 ≤ C / ε^17)).trans_eq ?_)
  field_simp
  ring

theorem Pencil.extend {a c x : ℝ} (h : Pencil V p Q v₀ 1 (κ/2) a)
    (he : 0 < ε) (hC : 0 ≤ C) (hκ : 0 < κ) (hw : ε^20 ≤ W)
    (small : 2*C*ε^3 ≤ min (1/4) (κ/8))
    (hx : |x-c| ≤ ε^20) (ha : |a-c| ≤ ε^20)
    (band : ∀ y, |y-c| ≤ W → Band P p V Q (C / ε^17) y) :
    Pencil V p Q v₀ (1/2) κ x := by
  have hp := drift he hC hw hx ha (fun y hy => (band y hy).normal)
  have hq := drift he hC hw hx ha (fun y hy => (band y hy).transverse)
  have hv := drift he hC hw hx ha (fun y hy => (band y hy).state)
  rw [Real.norm_eq_abs] at hp
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp small
  have px : 3/4 ≤ p x := by linarith only [h.slope,(abs_le.mp hp).1,h₁]
  refine ⟨by linarith only [px],?_,?_⟩
  · rw [← dist_eq_norm] at hv
    exact (dist_triangle _ (V a) _).trans (by linarith only [hv,h.state,h₂,hκ])
  · have hdiff : p a ≤ p x + 1/4 := by linarith only [(abs_le.mp hp).1,h₁]
    have hr := h.ratio.trans (mul_le_mul_of_nonneg_left hdiff (half_pos hκ).le)
    have qadd := norm_add_le (Q x-Q a) (Q a)
    rw [sub_add_cancel] at qadd
    linarith only [qadd,hq,h₂,hr,hκ,mul_le_mul_of_nonneg_left px hκ.le]

/-- The second derivatives are only charged on the two physical bands.
No Hⁿ bound or pressure label outside the old image [a,b] is used. -/
theorem of_image {a b l r : ℝ}
    (he : 0 < ε) (hC : 0 ≤ C) (hκ : 0 < κ) (hw : ε^20 ≤ W)
    (small : 2*C*ε^3 ≤ min (1/4) (κ/8))
    (ab : a < b) (left : |a-l| ≤ ε^20/2) (right : |b-r| ≤ ε^20/2)
    (lo : P a = A) (hi : P b = B)
    (inside : ∀ x ∈ Icc a b, HasDerivAt P (p x) x ∧ Pencil V p Q v₀ 1 (κ/2) x)
    (sides : ∀ x, |x-l| ≤ W ∨ |x-r| ≤ W → Band P p V Q (C / ε^17) x) :
    Margin P p (l-ε^20) (r+ε^20) A B (1/2) (ε^20/4) ∧
    (∀ x ∈ Icc (l-ε^20) (r+ε^20), Pencil V p Q v₀ (1/2) κ x) ∧
    Icc a b ⊆ Ioo (l-ε^20) (r+ε^20) := by
  have ep : 0 < ε^20 := by positivity
  obtain ⟨al,ar⟩ := abs_le.mp left
  obtain ⟨bl,br⟩ := abs_le.mp right
  have la : l-ε^20 < a := by linarith only [al,ep]
  have bu : b < r+ε^20 := by linarith only [br,ep]
  have width := la.trans (ab.trans bu)
  have sub : Icc a b ⊆ Ioo (l-ε^20) (r+ε^20) :=
    fun _ hx => ⟨la.trans_le hx.1,hx.2.trans_lt bu⟩
  have all (x : ℝ) (hx : x ∈ Icc (l-ε^20) (r+ε^20)) :
      HasDerivAt P (p x) x ∧ Pencil V p Q v₀ (1/2) κ x := by
    rcases le_total x a with h|h
    · have hx' : |x-l| ≤ ε^20 := abs_le.mpr
        ⟨by linarith only [hx.1],by linarith only [h,ar,ep]⟩
      have side := fun y hy => sides y (Or.inl hy)
      exact ⟨(side x (hx'.trans hw)).pressure,
        (inside a (left_mem_Icc.mpr ab.le)).2.extend he hC hκ hw small hx'
          (left.trans (half_le_self ep.le)) side⟩
    rcases le_total b x with h'|h'
    · have hx' : |x-r| ≤ ε^20 := abs_le.mpr
        ⟨by linarith only [h',bl,ep],by linarith only [hx.2]⟩
      have side := fun y hy => sides y (Or.inr hy)
      exact ⟨(side x (hx'.trans hw)).pressure,
        (inside b (right_mem_Icc.mpr ab.le)).2.extend he hC hκ hw small hx'
          (right.trans (half_le_self ep.le)) side⟩
    obtain ⟨diff,good⟩ := inside x ⟨h,h'⟩
    refine ⟨diff,(show (1:ℝ)/2 ≤ 1 by norm_num).trans good.slope,
      good.state.trans (half_le_self hκ.le),?_⟩
    exact good.ratio.trans (mul_le_mul_of_nonneg_right (half_le_self hκ.le)
      (zero_le_one.trans good.slope))
  have diff := fun x hx => (all x hx).1
  have slope := fun x hx => (all x hx).2.slope
  refine ⟨⟨width,diff,slope,?_,?_⟩,fun x hx => (all x hx).2,sub⟩
  · obtain ⟨x,hx,eq⟩ := FromGraph.branch_secant diff (left_mem_Icc.mpr width.le)
      (Ioo_subset_Icc_self (sub (left_mem_Icc.mpr ab.le))) la
    have cost := mul_le_mul_of_nonneg_right (slope x hx) (sub_nonneg.mpr la.le)
    linarith only [eq,cost,lo,al]
  · obtain ⟨x,hx,eq⟩ := FromGraph.branch_secant diff
      (Ioo_subset_Icc_self (sub (right_mem_Icc.mpr ab.le))) (right_mem_Icc.mpr width.le) bu
    have cost := mul_le_mul_of_nonneg_right (slope x hx) (sub_nonneg.mpr bu.le)
    linarith only [eq,cost,hi,br]

/-- Using all old labels rather than presuming an inverse on the physical
interval. The pressure origin is kept, as required by restart on the same row. -/
theorem of_graph {Φ J : ℝ → ℝ} {l r a b c : ℝ}
    (he : 0 < ε) (hC : 0 ≤ C) (hκ : 0 < κ) (hw : ε^20 ≤ W)
    (small : 2*C*ε^3 ≤ min (1/4) (κ/8))
    (ab : a < b) (left : |Φ a-l| ≤ ε^20/2) (right : |Φ b-r| ≤ ε^20/2)
    (graph : ∀ v ∈ Icc a b, HasDerivAt Φ (J v) v ∧ 0 < J v ∧ P (Φ v) = v+c ∧
      HasDerivAt P (p (Φ v)) (Φ v) ∧ Pencil V p Q v₀ 1 (κ/2) (Φ v))
    (sides : ∀ x, |x-l| ≤ W ∨ |x-r| ≤ W → Band P p V Q (C / ε^17) x) :
    Margin P p (l-ε^20) (r+ε^20) (a+c) (b+c) (1/2) (ε^20/4) ∧
    (∀ x ∈ Icc (l-ε^20) (r+ε^20), Pencil V p Q v₀ (1/2) κ x) ∧
    (∀ v ∈ Icc a b, Φ v ∈ Ioo (l-ε^20) (r+ε^20)) := by
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  have d := fun x hx => (graph x hx).1
  have mono := FromGraph.branch_strict d fun x hx => (graph x hx).2.1
  have core (x : ℝ) (hx : x ∈ Icc (Φ a) (Φ b)) :
      HasDerivAt P (p x) x ∧ Pencil V p Q v₀ 1 (κ/2) x := by
    obtain ⟨v,hv,rfl⟩ := intermediate_value_Icc ab.le (HasDerivAt.continuousOn d) hx
    exact (graph v hv).2.2.2
  obtain ⟨margin,pencil,room⟩ := of_image he hC hκ hw small (mono ha hb ab) left right
    (graph a ha).2.2.1 (graph b hb).2.2.1 core sides
  exact ⟨margin,pencil,fun v hv => room
    ⟨mono.monotoneOn ha hv hv.1,mono.monotoneOn hv hb hv.2⟩⟩

end MHDFourCusp.MHD.GraphVector.FixedWall
end

#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.Margin.unique
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.Margin.perturb
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.threshold
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.of_graph

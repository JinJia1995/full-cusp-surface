import MHDFourCusp.TiltedSpacingClosed
import MHDFourCusp.TiltedChartCubic
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Square-root control on all spatial axes of a closed pressure cell

The normal descent uses the signs on the two walls. On the other
axes one period of data suffices: translate the value and the two
actual derivatives of the line by the same integral period.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open Top.Joint.Fiber (atLabel)
open PressureRows (Chart HasD db dy)
open MaterialShrink (normalUnits)
open scoped ContDiff

local notation "τ" => (2*Real.pi)

variable {J : Point → ℝ} {a b : Strip.Point 2} {s ρ M : ℝ}

private theorem periodic_deriv {f v : ℝ → ℝ} {l : ℝ}
    (pf : Function.Periodic f τ) (pv : Function.Periodic v τ)
    (hf : ∀ t ∈ Icc l (l+τ), HasDerivAt f (v t) t) (t : ℝ) :
    HasDerivAt f (v t) t := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos t l
  have h := (hf _ (Ico_subset_Icc_self hn)).comp t ((hasDerivAt_id' t).sub_const (n • τ))
  have eq : f ∘ (fun x => x - n • τ) = f := funext (pf.zsmul n).sub_eq
  rw [eq,(pv.zsmul n).sub_eq,mul_one] at h
  exact h

private theorem periodic_letter {p : Point} (h : Function.Periodic J p) (i : Index) :
    Function.Periodic (step i J) p := by
  intro x
  change fderiv ℝ J (x+p) (Cartesian.e i) = fderiv ℝ J x (Cartesian.e i)
  rw [← fderiv_comp_add_right p,funext h]

private theorem spacing_axis {x : Point} {i : Index} {l r : ℝ}
    (hr : 0 < ρ) (hM : 0 < M) (center : (0:ℝ) ∈ Icc l r)
    (data : ∀ t ∈ Icc l r, let z := x + t • Cartesian.e i
      ContDiffAt ℝ ∞ J z ∧ 0 ≤ J z ∧ step i (step i J) z ≤ M)
    (ends : (step i J (x + l • Cartesian.e i) ≤ 0 ∧ 0 ≤ step i J (x + r • Cartesian.e i)) ∨
      (l+τ = r ∧ Function.Periodic J (τ • Cartesian.e i))) :
    |step i J x| ≤ (1+ρ^2*M/2)/ρ * Real.sqrt (J x) := by
  let X := fun t : ℝ => x + t • Cartesian.e i
  have ray (t) : HasDerivAt X (Cartesian.e i) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (Cartesian.e i)).const_add x
  have first (t) (ht : t ∈ Icc l r) :
      HasDerivAt (J ∘ X) ((step i J ∘ X) t) t :=
    ((data t ht).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (ray t)
  have second (t) (ht : t ∈ Icc l r) :
      HasDerivAt (step i J ∘ X) ((step i (step i J) ∘ X) t) t :=
    ((step_smooth (data t ht).1 i).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (ray t)
  suffices h : |(step i J ∘ X) 0| ≤ (1+ρ^2*M/2)/ρ * Real.sqrt ((J ∘ X) 0) by
    simpa only [Function.comp_apply,X,zero_smul,add_zero] using h
  rcases ends with ⟨left,right⟩ | ⟨len,per⟩
  · exact sqrt_spacing_closed hr hM center first second
      (fun t ht => (data t ht).2.2) (fun t ht => (data t ht).2.1) left right
  subst r
  have period {f : Point → ℝ} (h : Function.Periodic f (τ • Cartesian.e i)) :
      Function.Periodic (f ∘ X) τ := by
    intro t
    change f (x + (t+τ) • Cartesian.e i) = f (x + t • Cartesian.e i)
    rw [add_smul,← add_assoc,h]
  have pf := period per
  have pv := period (periodic_letter per i)
  have pa := period (periodic_letter (periodic_letter per i) i)
  refine sqrt_spacing_line hr hM (periodic_deriv pf pv first) (periodic_deriv pv pa second) ?_ ?_
  · intro t
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos t l
    rw [← (pa.zsmul n).sub_eq t]
    exact (data _ (Ico_subset_Icc_self hn)).2.2
  · intro t
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos t l
    rw [← (pf.zsmul n).sub_eq t]
    exact (data _ (Ico_subset_Icc_self hn)).2.1

private theorem axis_label (s : ℝ) (y : Icc a b) (j : Fin 3) (t : ℝ)
    (ht : t ∈ Icc (a j-y.val j) (b j-y.val j)) :
    ∃ z : Icc a b, atLabel s y + t • Cartesian.e (some j) = atLabel s z ∧
      z.val j = y.val j + t := by
  let w := y.val + t • (Pi.single j 1 : Strip.Point 2)
  have coord : w j = y.val j + t := by simp [w]
  have mem (k : Fin 3) : w k ∈ Icc (a k) (b k) := by
    by_cases hk : k = j
    · subst k
      rw [coord]
      exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    · have eq : w k = y.val k := by simp [w,Pi.single_apply,Ne.symm hk]
      rw [eq]
      exact ⟨y.property.1 k,y.property.2 k⟩
  refine ⟨⟨w,fun k => (mem k).1,fun k => (mem k).2⟩,?_,coord⟩
  change atLabel s y + t • Cartesian.e (some j) = atLabel s w
  simp only [w,atLabel,map_add,map_smul,Cartesian.spatial_single,add_assoc]

/-- No spacing, sign, or Hessian hypothesis is needed outside the box.
In particular the estimate includes the two normal endpoints and the
corners of the periodic representative. -/
theorem sqrt_spacing_axes (hr : 0 < ρ) (hM : 0 < M)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = τ)
    (per : ∀ j : Fin 2, Function.Periodic J (τ • dy j))
    (smooth : ∀ y : Icc a b, ContDiffAt ℝ ∞ J (atLabel s y))
    (nn : ∀ y : Icc a b, 0 ≤ J (atLabel s y))
    (upper : ∀ y : Icc a b, ∀ i : Index, i ≠ none → step i (step i J) (atLabel s y) ≤ M)
    (left : ∀ y : Icc a b, y.val 0 = a 0 → step (some 0) J (atLabel s y) ≤ 0)
    (right : ∀ y : Icc a b, y.val 0 = b 0 → 0 ≤ step (some 0) J (atLabel s y)) :
    ∀ y : Icc a b, ∀ i : Index, i ≠ none →
      |step i J (atLabel s y)| ≤ (1+ρ^2*M/2)/ρ * Real.sqrt (J (atLabel s y)) := by
  rintro y (_|j) hi
  · exact (hi rfl).elim
  have center : (0:ℝ) ∈ Icc (a j-y.val j) (b j-y.val j) :=
    ⟨sub_nonpos.mpr (y.property.1 j),sub_nonneg.mpr (y.property.2 j)⟩
  refine spacing_axis hr hM center ?_ ?_
  · intro t ht
    obtain ⟨z,hz,_⟩ := axis_label s y j t ht
    dsimp only
    rw [hz]
    exact ⟨smooth z,nn z,upper z _ hi⟩
  cases j using Fin.cases with
  | zero =>
    left
    have len := center.1.trans center.2
    obtain ⟨z,hz,h₀⟩ := axis_label s y 0 _ (left_mem_Icc.mpr len)
    obtain ⟨w,hw,h₁⟩ := axis_label s y 0 _ (right_mem_Icc.mpr len)
    rw [hz,hw]
    exact ⟨left z (by linarith only [h₀]),right w (by linarith only [h₁])⟩
  | succ j =>
    right
    exact ⟨by rw [lo j,up j]; ring,per j⟩

variable {q : Chart} {F : Point → Point} {ε : ℝ}

/-- Only the residual slots change units. In particular a bound on a
normalized second word pays the full, unscaled spacing Hessian entry. -/
theorem pulled_spacing_second_upper {x : Point} {i : Index}
    (h : Smooth q (F x)) (hf : ContDiffAt ℝ ∞ F x)
    (two : ‖jet [i,i] (normalUnits ε ∘ state q ∘ F) x‖ ≤ M) :
    step i (step i (q.J ∘ F)) x ≤ M := by
  let Z := normalUnits ε ∘ state q ∘ F
  let π : Q →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
  have hz : ContDiffAt ℝ ∞ Z x :=
    (normalUnits (X := State) ε).contDiff.contDiffAt.comp x (h.packed.comp x hf)
  change jet [i,i] (fun y => π (Z y)) x ≤ M
  rw [jet_linear hz π]
  let v := jet [i,i] Z x
  have bound : ‖π v‖ ≤ ‖v‖ :=
    (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v))
  rw [Real.norm_eq_abs] at bound
  exact (le_abs_self _).trans (bound.trans two)

/-- The three axes of the actual pulled chart. Periods are required
only of the position and the clock translation, not of its derivatives.
The second words are those of the normalized state on this slice. -/
theorem sqrt_spacing_pulled_axes (hr : 0 < ρ) (hM : 0 < M)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = τ)
    (per : ∀ j : Fin 2, Function.Periodic q.Φ (τ • dy j))
    (shift : ∀ (j : Fin 2) x, F (x + τ • dy j) = F x + τ • dy j)
    (smooth : ∀ y : Icc a b, Smooth q (F (atLabel s y)))
    (clock : ∀ y : Icc a b, ContDiffAt ℝ ∞ F (atLabel s y))
    (two : ∀ y : Icc a b, ∀ i : Index, i ≠ none →
      ‖jet [i,i] (normalUnits ε ∘ state q ∘ F) (atLabel s y)‖ ≤ M)
    (left : ∀ y : Icc a b, y.val 0 = a 0 → step (some 0) (q.J ∘ F) (atLabel s y) ≤ 0)
    (right : ∀ y : Icc a b, y.val 0 = b 0 → 0 ≤ step (some 0) (q.J ∘ F) (atLabel s y)) :
    ∀ y : Icc a b, ∀ i : Index, i ≠ none →
      |step i (q.J ∘ F) (atLabel s y)| ≤ (1+ρ^2*M/2)/ρ * Real.sqrt (q.J (F (atLabel s y))) := by
  refine sqrt_spacing_axes hr hM lo up ?_ ?_ (fun y => (smooth y).valid.positive.le)
    (fun y i hi => pulled_spacing_second_upper (smooth y) (clock y) (two y i hi)) left right
  · intro j x
    simp only [Function.comp_apply,shift]
    exact periodic_letter (per j) (some 0) (F x)
  · intro y
    exact (step_smooth (smooth y).graph (some 0)).comp _ (clock y)

/-- Wall signs may be checked in the original pressure chart, since
the transverse clock fixes the normal direction. -/
theorem pulled_spacing_normal {x : Point} (h : Smooth q (F x))
    (hn : HasD x db F db) :
    step (some 0) (q.J ∘ F) x = step (some 0) q.J (F x) :=
  ((HasD.eval ((step_smooth h.graph (some 0)).differentiableAt (by simp)) db).comp hn).value

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.sqrt_spacing_axes
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.sqrt_spacing_pulled_axes
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.pulled_spacing_normal

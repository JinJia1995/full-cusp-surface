import MHDFourCusp.Commuted

/-!
# Mixed derivatives in a characteristic chart

Write the label derivatives first, followed by the time derivatives at a
fixed label. The two orders commute for our smooth functions. We use a
rectangular range of indices so that the product rule can be proved
one direction at a time. Only rectangles with total top order at most
N will be used for the unknowns.

The samples will be points of principal rays. Bounds are uniform in
the sample, including its time and amplitude. The scale of a jet is
a function of the sample. This allows an unknown positive factor in
the comparison for the top order.
-/
set_option autoImplicit false
namespace MHDFourCusp.Mixed
open Set Filter Topology Commuted
open scoped ContDiff
noncomputable section

def label (k : ℕ) (f : Field) : Field := L^[k] f
def time (f : Field) := D (1,0) f
def part (k m : ℕ) (f : Field) := T m (label k f)

@[simp] theorem label_zero (f : Field) : label 0 f = f := rfl

theorem label_succ (k : ℕ) (f : Field) : label (k+1) f = label k (L f) :=
  Function.iterate_succ_apply _ _ _

theorem label_succ' (k : ℕ) (f : Field) : label (k+1) f = L (label k f) :=
  Function.iterate_succ_apply' _ _ _

theorem label_congr {f g : Field} {q : Point} (k : ℕ) (he : f =ᶠ[𝓝 q] g) :
    label k f =ᶠ[𝓝 q] label k g := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [label_succ',label_succ']
    exact (ih.fderiv (𝕜 := ℝ)).mono fun _ h => DFunLike.congr_fun h _

def Local (f : Field) (q : Point) := ∀ᶠ z in 𝓝 q, Smooth f z

theorem Local.here {f : Field} {q : Point} (h : Local f q) : Smooth f q :=
  Filter.Eventually.self_of_nhds h

theorem Local.deriv {f : Field} {q : Point} (h : Local f q) (v) : Local (D v f) q :=
  Filter.Eventually.mono h fun _ hz => D_smooth v hz

theorem Local.labels {f : Field} {q : Point} (h : Local f q) (k) :
    Local (label k f) q := by
  induction k with
  | zero => exact h
  | succ k ih => rw [label_succ']; exact ih.deriv _

/-- Commutation at arbitrary label order on a neighbourhood. -/
theorem commute {f : Field} {q : Point} (h : Local f q) (k : ℕ) :
    time (label k f) =ᶠ[𝓝 q] label k (time f) := by
  induction k with
  | zero => exact Filter.EventuallyEq.rfl
  | succ k ih =>
    rw [label_succ',label_succ']
    have hl := h.labels k
    unfold Local at hl
    filter_upwards [hl,ih.fderiv (𝕜 := ℝ)] with z hz he
    exact (T_L 1 hz).trans (DFunLike.congr_fun he _)

theorem part_succ {f : Field} {q : Point} (h : Local f q) (k m : ℕ) :
    part k (m+1) f q = part k m (time f) q := by
  unfold part
  rw [T_succ']
  exact T_congr m (commute h k)

class Sample (S : Type) where
  pt : S → Point

export Sample (pt)
abbrev Obs (S : Type) := S → Field
abbrev Weight (S : Type) := S → ℝ

variable {S : Type} [Sample S] {a b : Weight S} {f g : Obs S} {q m k n : ℕ}

/-- Each of the finitely many label derivatives has a time jet
at the same scale and with the same constant. -/
structure Box (q m : ℕ) (a : Weight S) (f : Obs S) : Prop where
  reg : ∀ s, Local (f s) (pt s)
  nonneg : ∀ s, 0 ≤ a s
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s k, k ≤ q → Jet m (pt s) (label k (f s)) (C*a s)

namespace Box

theorem of_bound (reg : ∀ s, Local (f s) (pt s)) (pos : ∀ s, 0 ≤ a s)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ s k, k ≤ q → ∀ n ≤ m,
      |part k n (f s) (pt s)| ≤ C*a s) : Box q m a f :=
  ⟨reg,pos,C,hc,fun s k hk => ⟨((reg s).labels k).here,h s k hk⟩⟩

theorem top (h : Box q m a f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |part q m (f s) (pt s)| ≤ C*a s := by
  obtain ⟨C,hc,hb⟩ := h.bound
  exact ⟨C,hc,fun s => (hb s q le_rfl).bound m le_rfl⟩

theorem restrict (h : Box q m a f) (hk : k ≤ q) (hn : n ≤ m) : Box k n a f := by
  obtain ⟨C,hc,hb⟩ := h.bound
  exact of_bound h.reg h.nonneg hc (fun s j hj l hl =>
    (hb s j (hj.trans hk)).bound l (hl.trans hn))

theorem mono (h : Box q m a f) (he : ∀ s, a s ≤ b s) : Box q m b f := by
  obtain ⟨C,hc,hb⟩ := h.bound
  exact ⟨h.reg,fun s => (h.nonneg s).trans (he s),C,hc,fun s k hk =>
    (hb s k hk).mono (mul_le_mul_of_nonneg_left (he s) hc)⟩

theorem congr (h : Box q m a f) (he : ∀ s, f s =ᶠ[𝓝 (pt s)] g s) : Box q m a g := by
  have hr (s) : Local (g s) (pt s) := by
    have hf := h.reg s
    unfold Local at *
    filter_upwards [hf,(he s).eventuallyEq_nhds] with z hz hz'
    exact hz.congr_of_eventuallyEq hz'.symm
  obtain ⟨C,hc,hb⟩ := h.bound
  refine of_bound hr h.nonneg hc ?_
  intro s j hj l hl
  rw [part, ← T_congr l (label_congr j (he s))]
  exact (hb s j hj).bound l hl

theorem zero_label (h : Box q m a f) : Box 0 m a f :=
  h.restrict (Nat.zero_le _) le_rfl

theorem drop (h : Box (q+1) m a f) : Box q m a (fun s => L (f s)) := by
  obtain ⟨C,hc,hb⟩ := h.bound
  refine ⟨fun s => (h.reg s).deriv _,h.nonneg,C,hc,fun s k hk => ?_⟩
  rw [←label_succ]
  exact hb s (k+1) (Nat.succ_le_succ hk)

theorem raise (h : Box 0 m a f) (hd : Box q m a (fun s => L (f s))) : Box (q+1) m a f := by
  obtain ⟨C,hc,hb⟩ := h.bound
  obtain ⟨D,_,he⟩ := hd.bound
  refine ⟨h.reg,h.nonneg,max C D,le_max_of_le_left hc,?_⟩
  rintro s (_|k) hk
  · exact (hb s 0 le_rfl).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.nonneg s))
  · rw [label_succ]
    exact (he s k (Nat.le_of_succ_le_succ hk)).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.nonneg s))

theorem dt (h : Box q (m+1) a f) : Box q m a (fun s => time (f s)) := by
  obtain ⟨C,hc,hb⟩ := h.bound
  refine of_bound (fun s => (h.reg s).deriv _) h.nonneg hc ?_
  intro s k hk n hn
  rw [←part_succ (h.reg s)]
  exact (hb s k hk).bound _ (Nat.succ_le_succ hn)

theorem extend (h : Box q 0 a f) (hd : Box q m a (fun s => time (f s))) :
    Box q (m+1) a f := by
  obtain ⟨C,hc,hb⟩ := h.bound
  obtain ⟨D,_,he⟩ := hd.bound
  refine of_bound h.reg h.nonneg (show 0 ≤ max C D from le_max_of_le_left hc) ?_
  rintro s k hk (_|n) hn
  · exact ((hb s k hk).bound 0 le_rfl).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.nonneg s))
  · rw [part_succ (h.reg s)]
    exact ((he s k hk).bound n (Nat.le_of_succ_le_succ hn)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.nonneg s))


theorem add (hf : Box q m a f) (hg : Box q m a g) :
    Box q m a (fun s z => f s z + g s z) := by
  induction q generalizing f g with
  | zero =>
    obtain ⟨C,hc,hb⟩ := hf.bound
    obtain ⟨D,hd,he⟩ := hg.bound
    refine ⟨?_,hf.nonneg,C+D,add_nonneg hc hd,?_⟩
    · intro s
      exact Filter.Eventually.mono (Filter.Eventually.and (hf.reg s) (hg.reg s))
        (fun _ h => h.1.add h.2)
    intro s k hk
    rw [Nat.eq_zero_of_le_zero hk,add_mul]
    exact (hb s 0 le_rfl).add (he s 0 le_rfl)
  | succ q ih =>
    refine (ih (hf.restrict (Nat.le_succ _) le_rfl) (hg.restrict (Nat.le_succ _) le_rfl)).zero_label.raise ?_
    apply (ih hf.drop hg.drop).congr
    intro s
    filter_upwards [show ∀ᶠ z in 𝓝 (pt s), Smooth (f s) z from hf.reg s,
      show ∀ᶠ z in 𝓝 (pt s), Smooth (g s) z from hg.reg s] with z h k
    unfold L D
    rw [fderiv_add (h.differentiableAt (by simp)) (k.differentiableAt (by simp))]
    rfl

theorem mul (hf : Box q m a f) (hg : Box q m b g) :
    Box q m (fun s => a s * b s) (fun s z => f s z * g s z) := by
  induction q generalizing f g with
  | zero =>
    obtain ⟨C,hc,hb⟩ := hf.bound
    obtain ⟨E,hd,he⟩ := hg.bound
    refine ⟨?_,fun s => mul_nonneg (hf.nonneg s) (hg.nonneg s),2^m*(C*E),by positivity,?_⟩
    · intro s
      exact Filter.Eventually.mono (Filter.Eventually.and (hf.reg s) (hg.reg s))
        (fun _ h => h.1.mul h.2)
    intro s k hk
    rw [Nat.eq_zero_of_le_zero hk]
    exact ((hb s 0 le_rfl).mul (he s 0 le_rfl)).mono (le_of_eq (by ring))
  | succ q ih =>
    refine (ih (hf.restrict (Nat.le_succ _) le_rfl) (hg.restrict (Nat.le_succ _) le_rfl)).zero_label.raise ?_
    apply ((ih hf.drop (hg.restrict (Nat.le_succ _) le_rfl)).add
      (ih (hf.restrict (Nat.le_succ _) le_rfl) hg.drop)).congr
    intro s
    filter_upwards [show ∀ᶠ z in 𝓝 (pt s), Smooth (f s) z from hf.reg s,
      show ∀ᶠ z in 𝓝 (pt s), Smooth (g s) z from hg.reg s] with z h k
    unfold L D
    rw [((h.differentiableAt (by simp)).hasFDerivAt.mul
      (k.differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring


theorem constant (c : ℝ) (ha : ∀ s, 0 ≤ a s) (hc : ∀ s, |c| ≤ a s) :
    Box q m a (fun _ _ => c) := by
  have tz (m : ℕ) : T m (fun _ => (0:ℝ)) = fun _ => 0 := by
    induction m with
    | zero => rfl
    | succ n ih => rw [T_succ,ih]; funext; simp [D]
  have lz (q : ℕ) : label q (fun _ => (0:ℝ)) = fun _ => 0 := by
    induction q with
    | zero => rfl
    | succ n ih => rw [label_succ',ih]; funext; simp [L,D]
  refine of_bound (fun _ => Filter.Eventually.of_forall fun _ => contDiffAt_const)
    ha zero_le_one ?_
  rintro s (_|k) _ n _
  · cases n with
    | zero => simpa only [one_mul] using hc s
    | succ n =>
      have e : D (1,0) (fun _ => c) = fun _ => 0 := by funext; simp [D]
      simp only [part,label_zero,T_succ',e,tz,abs_zero,one_mul]
      exact ha s
  · have e : L (fun _ => c) = fun _ => 0 := by funext; simp [L,D]
    simp only [part,label_succ,e,lz,tz,abs_zero,one_mul]
    exact ha s

theorem sum {ι : Type} [Fintype ι] {F : ι → Obs S}
    (ha : ∀ s, 0 ≤ a s) (hf : ∀ i, Box q m a (F i)) :
    Box q m a (fun s z => ∑ i, F i s z) := by
  classical
  suffices h : ∀ l : Finset ι, Box q m a (fun s z => ∑ i ∈ l, F i s z) from h _
  intro l
  induction l using Finset.induction_on with
  | empty => simpa using (constant (q := q) (m := m) 0 ha (by simpa))
  | @insert i l hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem neg (hf : Box q m a f) : Box q m a (fun s z => -f s z) := by
  have k : Box q m (fun _ : S => 1) (fun _ _ => -1) :=
    constant (-1) (fun _ => zero_le_one) (by simp)
  simpa only [one_mul,neg_one_mul] using k.mul hf

theorem sub (hf : Box q m a f) (hg : Box q m a g) :
    Box q m a (fun s z => f s z - g s z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem left (hf : Box q m (fun _ => 1) f) (hg : Box q m a g) :
    Box q m a (fun s z => f s z * g s z) := by
  simpa only [one_mul] using hf.mul hg

theorem right (hf : Box q m a f) (hg : Box q m (fun _ => 1) g) :
    Box q m a (fun s z => f s z * g s z) := by
  simpa only [mul_one] using hf.mul hg

/-- Adjoin only the missing top label order. -/
theorem adjoin (hf : Box q 0 a f) {C : ℝ} (hc : 0 ≤ C)
    (ht : ∀ s, |label (q+1) (f s) (pt s)| ≤ C*a s) : Box (q+1) 0 a f := by
  obtain ⟨D,hd,hb⟩ := hf.bound
  refine of_bound hf.reg hf.nonneg (add_nonneg hd hc) ?_
  intro s j hj n hn
  rw [Nat.eq_zero_of_le_zero hn,add_mul]
  rcases (Nat.le_succ_iff.mp hj) with h|h
  · exact ((hb s j h).bound 0 le_rfl).trans
      (le_add_of_nonneg_right (mul_nonneg hc (hf.nonneg s)))
  · rw [h]
    exact (ht s).trans (le_add_of_nonneg_left (mul_nonneg hd (hf.nonneg s)))

end Box

end
end MHDFourCusp.Mixed

import MHDFourCusp.PressureChart
import RawSource

/-!
# Local Leibniz rules for the MHD pressure equations

Commuting an operator-valued coefficient through an ordered word of
derivatives gives a sum over assignments of positions to the two
factors. We use the upstream splitting lists to retain multiplicities.
The coefficient acts on a vector rather than a scalar. Smoothness is
local at the point under consideration.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open Cusp.Commutator (splits)
open scoped ContDiff

abbrev Index := Cartesian.Index 2
abbrev Point := Cartesian.Space 2
abbrev Word := List Index

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : Point}

abbrev step (i : Index) (f : Point → E) := Chain.directional Cartesian.e i f
abbrev jet (α : Word) (f : Point → E) := Chain.mixed Cartesian.e α f

theorem jet_cons (i : Index) (α : Word) (f : Point → E) :
    jet (i::α) f = jet α (step i f) := Chain.mixed_cons _ _ _ _

theorem step_smooth {f : Point → E} (hf : ContDiffAt ℝ ∞ f x) (i : Index) :
    ContDiffAt ℝ ∞ (step i f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem jet_smooth {f : Point → E} (hf : ContDiffAt ℝ ∞ f x) (α : Word) :
    ContDiffAt ℝ ∞ (jet α f) x := by
  induction α generalizing f with
  | nil => exact hf
  | cons i α ih => rw [jet_cons]; exact ih (step_smooth hf i)

theorem jet_congr {f g : Point → E} (h : f =ᶠ[𝓝 x] g) (α : Word) :
    jet α f =ᶠ[𝓝 x] jet α g := Germ.mixed_eventuallyEq Cartesian.e α h

private theorem nearby {f : Point → E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
    fun _ h => h.differentiableAt le_rfl

theorem swap {f : Point → E} (hf : ContDiffAt ℝ ∞ f x) (i j : Index) :
    step i (step j f) =ᶠ[𝓝 x] step j (step i f) :=
  ((hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by decide)).mono
    fun _ h => PressureRows.HasD.commute h _ _

theorem commute {f : Point → E} (hf : ContDiffAt ℝ ∞ f x) (α : Word) (j : Index) :
    jet α (step j f) x = step j (jet α f) x := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    rw [jet_cons, jet_cons, (jet_congr (swap hf i j) α).self_of_nhds]
    exact ih (step_smooth hf i)

theorem restore {f : Point → E} (hf : ContDiffAt ℝ ∞ f x)
    {α : Word} {i : Index} (hi : i ∈ α) :
    jet (α.erase i) (step i f) x = jet α f x := by
  induction α generalizing f with
  | nil => simp at hi
  | cons j α ih =>
    by_cases hj : j = i
    · subst j
      rw [List.erase_cons_head, jet_cons]
    · rw [List.erase_cons_tail (not_beq_of_ne hj), jet_cons, jet_cons,
        (jet_congr (swap hf j i) _).self_of_nhds]
      exact ih (step_smooth hf j) ((List.mem_cons.mp hi).resolve_left (Ne.symm hj))

theorem jet_add {f g : Point → E} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (α : Word) :
    jet α (fun z => f z + g z) x = jet α f x + jet α g x := by
  induction α generalizing f g with
  | nil => rfl
  | cons i α ih =>
    have he : step i (fun z => f z + g z) =ᶠ[𝓝 x] fun z => step i f z + step i g z := by
      filter_upwards [nearby hf, nearby hg] with z hz hw
      exact DFunLike.congr_fun (hz.hasFDerivAt.add hw.hasFDerivAt).fderiv _
    rw [jet_cons, (jet_congr he α).self_of_nhds, jet_cons, jet_cons]
    exact ih (step_smooth hf i) (step_smooth hg i)

theorem jet_linear {f : Point → E} (hf : ContDiffAt ℝ ∞ f x) (L : E →L[ℝ] F)
    (α : Word) : jet α (fun z => L (f z)) x = L (jet α f x) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    have he : step i (fun z => L (f z)) =ᶠ[𝓝 x] fun z => L (step i f z) := by
      filter_upwards [nearby hf] with z hz
      exact (PressureRows.HasD.eval hz (Cartesian.e i) |>.linear L).value
    rw [jet_cons, (jet_congr he α).self_of_nhds, jet_cons]
    exact ih (step_smooth hf i)

theorem jet_zero (α : Word) : jet α (fun _ => (0:E)) x = 0 := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    have h : step i (fun _ : Point => (0:E)) = fun _ => 0 := by
      funext z
      simp [step, Chain.directional]
    rw [jet_cons, h, ih]

/-- A product for each ordered split with at least k derivatives on A. -/
def terms (k : ℕ) (α : Word) (A : Point → E →L[ℝ] F) (Y : Point → E) (x : Point) :=
  ((splits k α).map fun s => jet s.1 A x (jet s.2 Y x)).sum

variable {A : Point → E →L[ℝ] F} {Y : Point → E}

theorem terms_cons (k : ℕ) (i : Index) (α : Word) (A : Point → E →L[ℝ] F)
    (Y : Point → E) (x : Point) :
    terms k (i::α) A Y x =
      terms (k-1) α (step i A) Y x + terms k α A (step i Y) x := by
  simp [terms, splits, List.map_map, Function.comp_def, jet_cons]

theorem leibniz (hA : ContDiffAt ℝ ∞ A x) (hY : ContDiffAt ℝ ∞ Y x) (α : Word) :
    jet α (fun z => A z (Y z)) x = terms 0 α A Y x := by
  induction α generalizing A Y with
  | nil => simp [terms, splits, jet, Chain.mixed, Commutator.mixed]
  | cons i α ih =>
    have he : step i (fun z => A z (Y z)) =ᶠ[𝓝 x]
        fun z => step i A z (Y z) + A z (step i Y z) := by
      filter_upwards [nearby hA, nearby hY] with z ha hy
      exact ((PressureRows.HasD.eval ha (Cartesian.e i)).apply
        (PressureRows.HasD.eval hy _)).value
    rw [jet_cons, (jet_congr he α).self_of_nhds, jet_add ((step_smooth hA i).clm_apply hY)
      (hA.clm_apply (step_smooth hY i)), ih (step_smooth hA i) hY,
      ih hA (step_smooth hY i), terms_cons]

theorem separate (α : Word) (A : Point → E →L[ℝ] F) (Y : Point → E) (x : Point) :
    terms 0 α A Y x = A x (jet α Y x) + terms 1 α A Y x := by
  induction α generalizing Y with
  | nil => simp [terms, splits, jet, Chain.mixed, Commutator.mixed]
  | cons i α ih =>
    rw [terms_cons, terms_cons, ih (step i Y), jet_cons]
    simp only [Nat.reduceSub]
    abel


def single (α : Word) (A : Point → E →L[ℝ] F) (Y : Point → E) (x : Point) (i : Index) :=
  α.count i • step i A x (jet (α.erase i) Y x)

theorem single_cons (hY : ContDiffAt ℝ ∞ Y x) (i j : Index) (α : Word)
    (A : Point → E →L[ℝ] F) :
    single (j::α) A Y x i =
      (if j = i then step j A x (jet α Y x) else 0) + single α A (step j Y) x i := by
  unfold single
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl, List.count_cons_self, List.erase_cons_head, add_smul, one_smul]
    by_cases hi : i ∈ α
    · rw [restore hY hi, add_comm]
    · simp [List.count_eq_zero_of_not_mem hi]
  · rw [if_neg hj, zero_add, List.count_cons_of_ne hj,
      List.erase_cons_tail (not_beq_of_ne hj), jet_cons]

theorem singletons (hY : ContDiffAt ℝ ∞ Y x) (α : Word) (A : Point → E →L[ℝ] F) :
    terms 1 α A Y x = (∑ i, single α A Y x i) + terms 2 α A Y x := by
  induction α generalizing Y with
  | nil => simp [terms, splits, single]
  | cons j α ih =>
    have hs : (∑ i, single (j::α) A Y x i) =
        step j A x (jet α Y x) + ∑ i, single α A (step j Y) x i := by
      simp only [single_cons hY _ j α A, Finset.sum_add_distrib]
      simp
    rw [hs, terms_cons, terms_cons, ih (step_smooth hY j)]
    simp only [Nat.reduceSub]
    rw [separate]
    abel

/-- Discard the unique split with every derivative on A. -/
def interior (k : ℕ) (α : Word) (A : Point → E →L[ℝ] F) (Y : Point → E) (x : Point) :=
  ((splits k α).map fun s => if s.2 = [] then 0 else jet s.1 A x (jet s.2 Y x)).sum

theorem endpoint {k : ℕ} {α : Word} (hk : k ≤ α.length) (A : Point → E →L[ℝ] F)
    (Y : Point → E) (x : Point) :
    terms k α A Y x = jet α A x (Y x) + interior k α A Y x := by
  induction α generalizing k A with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    simp [terms, splits, interior, jet, Chain.mixed, Commutator.mixed]
  | cons i α ih =>
    have h : k - 1 ≤ α.length := by simp only [List.length_cons] at hk; omega
    rw [terms_cons, ih h (step i A), jet_cons, add_assoc]
    simp [interior, splits, terms, Function.comp_def, List.map_map, jet_cons]

theorem interior_order {α β γ : Word} (h : (β,γ) ∈ splits 2 α) (hγ : γ ≠ []) :
    2 ≤ β.length ∧ β.length < α.length ∧ γ.length + 1 < α.length := by
  obtain ⟨hb, he⟩ := Commutator.order_of_split h
  have hg := List.length_pos_of_ne_nil hγ
  omega

/-- For α = i :: β this remainder contains derivatives only through
order |β| of the state, including those inside the composed derivative. -/
def nonlinear (α : Word) (f : E → F) (q : Point → E) (x : Point) : F :=
  match α with
  | [] => 0
  | i::β => terms 1 β ((fderiv ℝ f) ∘ q) (step i q) x

theorem nonlinear_order {α β γ : Word} (h : (β,γ) ∈ splits 1 α) :
    1 ≤ β.length ∧ β.length ≤ α.length ∧ γ.length + 1 ≤ α.length := by
  obtain ⟨hb, he⟩ := Commutator.order_of_split h
  omega

theorem chain {q : Point → E} {f : E → F} (hq : ContDiffAt ℝ ∞ q x)
    (hf : ContDiffAt ℝ ∞ f (q x)) {α : Word} (ha : α ≠ []) :
    jet α (f ∘ q) x = fderiv ℝ f (q x) (jet α q x) + nonlinear α f q x := by
  cases α with
  | nil => contradiction
  | cons i α =>
    have he : step i (f ∘ q) =ᶠ[𝓝 x] fun z => (fderiv ℝ f (q z)) (step i q z) := by
      filter_upwards [nearby hq, hq.continuousAt.tendsto.eventually
        (((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
          fun _ h => h.differentiableAt le_rfl)] with z hz hw
      exact DFunLike.congr_fun (fderiv_comp z hw hz) _
    have hd := (hf.fderiv_right (m := ∞) (by simp)).comp x hq
    rw [jet_cons, (jet_congr he α).self_of_nhds, jet_cons]
    exact (leibniz hd (step_smooth hq i) α).trans (separate α _ _ _)


/-! ## The full array of first derivatives -/

abbrev Grad (E : Type) := Index → E

def gradient (q : Point → E) (x : Point) (i : Index) := step i q x

variable {q : Point → E}

theorem gradient_smooth (hq : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (gradient q) x := contDiffAt_pi.mpr (step_smooth hq)

theorem jet_gradient (hq : ContDiffAt ℝ ∞ q x) (α : Word) (i : Index) :
    jet α (gradient q) x i = jet α (step i q) x :=
  (jet_linear (gradient_smooth hq) (ContinuousLinearMap.proj i) α).symm

theorem commute_gradient (hq : ContDiffAt ℝ ∞ q x) (α : Word) :
    jet α (gradient q) x = gradient (jet α q) x :=
  funext fun i => (jet_gradient hq α i).trans (commute hq α i)

theorem operator_smooth {T : E → F →L[ℝ] G} {z : E}
    (h : ContDiffAt ℝ ∞ (fun p : E × F => T p.1 p.2) (z,0)) :
    ContDiffAt ℝ ∞ T z := by
  have hd := ContDiffAt.fderiv (f := fun p v => T p v) (g := fun _ => (0:F))
    (m := ∞) h contDiffAt_const (by simp)
  simpa only [ContinuousLinearMap.fderiv] using hd

variable {T : E → Grad E →L[ℝ] F} {f : E → F}

def error (α : Word) (T : E → Grad E →L[ℝ] F) (f : E → F)
    (q : Point → E) (x : Point) : F :=
  jet α (f ∘ q) x - terms 1 α (T ∘ q) (gradient q) x

/-- The source contains no derivative of q of order |α|+1. -/
theorem differentiated (hq : ContDiffAt ℝ ∞ q x) (hT : ContDiffAt ℝ ∞ T (q x))
    (he : ∀ᶠ y in 𝓝 x, T (q y) (gradient q y) = f (q y)) (α : Word) :
    T (q x) (gradient (jet α q) x) = error α T f q x := by
  have hh : (fun z => T (q z) (gradient q z)) =ᶠ[𝓝 x] f ∘ q := he
  have hd := jet_congr hh α |>.self_of_nhds
  have hz := leibniz (hT.comp x hq) (gradient_smooth hq) α
  rw [separate, commute_gradient hq α] at hz
  exact eq_sub_of_add_eq (hz.symm.trans hd)

def linear (T : E → Grad E →L[ℝ] F) (f : E → F)
    (q : Point → E) (x : Point) : E →L[ℝ] F :=
  fderiv ℝ f (q x) -
    (ContinuousLinearMap.apply ℝ F (gradient q x)).comp (fderiv ℝ T (q x))

theorem linear_apply (T : E → Grad E →L[ℝ] F) (f : E → F)
    (q : Point → E) (x : Point) (w : E) :
    linear T f q x w = fderiv ℝ f (q x) w - fderiv ℝ T (q x) w (gradient q x) := rfl

theorem first (hq : ContDiffAt ℝ ∞ q x) (hT : ContDiffAt ℝ ∞ T (q x))
    (hf : ContDiffAt ℝ ∞ f (q x)) (i : Index) :
    error [i] T f q x = linear T f q x (step i q x) := by
  have hd := chain hq hT (α := [i]) (by simp)
  rw [error, chain hq hf (α := [i]) (by simp), terms_cons]
  simp only [nonlinear, terms, splits, List.map_nil, List.sum_nil, add_zero,
    List.map_cons, List.sum_cons, jet_cons] at hd ⊢
  change step i (T ∘ q) x = fderiv ℝ T (q x) (step i q x) at hd
  change _ - step i (T ∘ q) x (gradient q x) = _
  rw [hd]
  rfl

/-- Split the input of the singleton time hit into its time entry and
the three remaining spatial entries. -/
def timeHit (α : Word) (T : E → Grad E →L[ℝ] F) (q : Point → E) (x : Point) :=
  α.count none • step none (T ∘ q) x (Pi.single none (jet α q x))

def other (α : Word) (T : E → Grad E →L[ℝ] F) (q : Point → E) (x : Point) :=
  α.count none • step none (T ∘ q) x
    (fun i => if i = none then 0 else jet (α.erase none) (gradient q) x i) +
  ∑ i ∈ Finset.univ.erase (none : Index), single α (T ∘ q) (gradient q) x i

theorem single_split (hq : ContDiffAt ℝ ∞ q x) (α : Word)
    (T : E → Grad E →L[ℝ] F) :
    (∑ i, single α (T ∘ q) (gradient q) x i) = timeHit α T q x + other α T q x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (none : Index)), timeHit, other, ← add_assoc]
  congr 1
  unfold single
  by_cases ht : none ∈ α
  · have hp : jet (α.erase none) (gradient q) x =
        Pi.single none (jet α q x) +
          (fun i => if i = none then 0 else jet (α.erase none) (gradient q) x i) := by
      funext j
      cases j with
      | none => simp [jet_gradient hq, restore hq ht]
      | some j => simp
    rw [← smul_add, ← map_add, ← hp]
  · simp [List.count_eq_zero_of_not_mem ht]

def rest (α : Word) (T : E → Grad E →L[ℝ] F) (f : E → F)
    (q : Point → E) (x : Point) :=
  nonlinear α f q x - nonlinear α T q x (gradient q x) -
    other α T q x - interior 2 α (T ∘ q) (gradient q) x

/-- The derivative on every coefficient and the unique exceptional
time term are removed before placing the remaining terms in `rest`. -/
theorem split (hq : ContDiffAt ℝ ∞ q x) (hT : ContDiffAt ℝ ∞ T (q x))
    (hf : ContDiffAt ℝ ∞ f (q x)) {α : Word} (hn : 2 ≤ α.length) :
    error α T f q x =
      linear T f q x (jet α q x) - timeHit α T q x + rest α T f q x := by
  have ha : α ≠ [] := by intro h; simp [h] at hn
  rw [error, chain hq hf ha, singletons (gradient_smooth hq), single_split hq,
    endpoint hn, chain hq hT ha, ContinuousLinearMap.add_apply, linear_apply, rest]
  abel

end MHDFourCusp.MHD.PressureWord
end


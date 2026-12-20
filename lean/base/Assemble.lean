import Errors
import Selection
import FaadiBruno

/-!
# The weighted composition estimate and its top order remainder

The input consists of bounds on derivatives of the graph perturbation.
No estimate of a nonlinear composition is included in the input. In each
ordered partition we first subtract the reference, then decide which
factors to put in the square integral. The density can be removed from
the remainder because the single block has already been taken out.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

variable {T Ω ι E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem smooth (e : ι → E) (α : List ι) {q : E → F} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (mixed e α q) := by
  induction α generalizing q with
  | nil => exact hq
  | cons i α ih =>
    rw [mixed_cons]
    exact ih ((contDiff_infty_iff_fderiv.mp hq).2.clm_apply contDiff_const)

def magnitude (e : ι → E) (X : T → Ω → E) (q r : T → E → F) (α : List ι)
    (s : T) (z : Ω) := ‖mixed e α (q s) (X s z) - mixed e α (r s) (X s z)‖

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [DecidableEq ι]

structure Data (m : Measure Ω) (P : Family T Ω) (d N : ℕ)
    (e : ι → E) (t : ι) (X : T → Ω → E) (q r : T → E → F) (K : Set F) (C : ℝ) : Prop where
  dim : 2 ≤ d
  comp : IsCompact K
  convex : Convex ℝ K
  cont : ∀ s, Continuous (X s)
  state : ∀ s, ContDiff ℝ ∞ (q s)
  ref : ∀ s, ContDiff ℝ ∞ (r s)
  here : ∀ s z, q s (X s z) ∈ K
  there : ∀ s z, r s (X s z) ∈ K
  background : ∀ α : List ι, α.length ≤ N → ∀ s z, ‖mixed e α (r s) (X s z)‖ ≤ C
  bounds : Selection.Factors m P d N List.length (fun α => α.count t)
    (magnitude e X q r) (fun _ => C)

variable {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C : ℝ} {f : F → G}
  {α : List ι}

theorem Data.factors (h : Data m P d N e t X q r K C) {κ : Type*} (β : κ → List ι) :
    Selection.Factors m P d N (fun i => (β i).length) (fun i => (β i).count t)
      (fun i => magnitude e X q r (β i)) (fun _ => C) :=
  ⟨fun i => h.bounds.nonneg (β i), fun i => h.bounds.cont (β i),
    fun i => h.bounds.energy (β i), fun i => h.bounds.low (β i),
    fun i => h.bounds.high (β i)⟩

def term (e : ι → E) (α : List ι) (f : F → G) (X : T → Ω → E) (q r : T → E → F)
    (c : OrderedFinpartition α.length) (s : T) (z : Ω) :=
  iteratedFDeriv ℝ c.length f (q s (X s z)) (fun i => mixed e (block α c i) (q s) (X s z)) -
  iteratedFDeriv ℝ c.length f (r s (X s z)) (fun i => mixed e (block α c i) (r s) (X s z))

theorem subset_orders (α : List ι) (t : ι) (c : OrderedFinpartition α.length)
    (S : Finset (Fin c.length)) :
    ∑ i ∈ S, (block α c i).length ≤ α.length ∧
    ∑ i ∈ S, (block α c i).count t ≤ α.count t :=
  ⟨(Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => Nat.zero_le _)).trans_eq (sum_length α c),
   (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => Nat.zero_le _)).trans_eq (sum_count α c t)⟩

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

/- Use the same subtraction for the original norm and the unweighted remainder. -/
set_option maxHeartbeats 650000 in
theorem Data.contract (h : Data m P d N e t X q r K C) (hf : ContDiff ℝ ∞ f)
    (hn : α.length ≤ N) (c : OrderedFinpartition α.length)
    {R : Family T Ω} {w : T → ℝ} (hw : ∀ s, 0 ≤ w s)
    (base : Control m R w (magnitude e X q r []))
    (prod : ∀ S : Finset (Fin c.length), S.Nonempty →
      Control m R w (fun s z => ∏ i ∈ S, magnitude e X q r (block α c i) s z)) :
    Control m R w (term e α f X q r c) := by
  have each (i : Fin c.length) : (block α c i).length ≤ N :=
    ((Finset.single_le_sum (f := fun j => (block α c j).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (sum_length α c)).trans hn
  obtain ⟨L,hL,hA,hLip⟩ := Contraction.coefficient h.comp h.convex hf c.length
  refine Contraction.difference (m := m) (P := R)
    (fun s z => iteratedFDeriv ℝ c.length f (q s (X s z)))
    (fun s z => iteratedFDeriv ℝ c.length f (r s (X s z)))
    (fun s z i => mixed e (block α c i) (q s) (X s z))
    (fun s z i => mixed e (block α c i) (r s) (X s z))
    hw (C := fun _ => C) (fun _ => h.bounds.nonneg [])
    (fun s z i => h.background _ (each i) s z) hL
    (fun s z => hA _ (h.here s z)) ?_ prod
  refine base.scale hL ?_
  intro s z
  rw [magnitude, norm_norm]
  exact hLip _ (h.here s z) _ (h.there s z)

/-- The coefficient and every nonempty subset have the right weight.
This includes order zero, when the partition has no blocks. -/
theorem Data.control (h : Data m P d N e t X q r K C) (hf : ContDiff ℝ ∞ f)
    (hn : α.length ≤ N) :
    Control m P (Slice.weight P d α.length (α.count t))
      (fun s z => mixed e α ((f ∘ q s) - (f ∘ r s)) (X s z)) := by
  have hw (s : T) := (Slice.positive P d α.length (α.count t) s).le
  have h0 := of_size (w := Slice.weight P d 0 0) (P := P)
    (h.bounds.cont []) (h.bounds.nonneg []) (h.bounds.energy [] (Nat.zero_le N))
  have base : Control m P (Slice.weight P d α.length (α.count t)) (magnitude e X q r []) := by
    refine h0.relax ?_
    intro s
    change ρ (P.μ s) (s₀ d) α.length (α.count t) ≤ ρ (P.μ s) (s₀ d) ↑(0 : ℕ) ↑(0 : ℕ)
    simp only [Nat.cast_zero]
    exact Real.rpow_le_rpow_of_exponent_ge (P.pos s) (P.small s)
      (b_mono _ (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have total := Control.sum (m := m) (P := P) Finset.univ (term e α f X q r) hw (by
    intro c _
    refine h.contract hf hn c hw base ?_
    intro S hS
    have hb := subset_orders α t c S
    exact Selection.composition (h.factors (block α c)) S hS h.dim hn hb.1 hb.2)
  refine total.of_eq ?_
  intro s z
  rw [mixed_sub e α (hf.comp (h.state s)) (hf.comp (h.ref s)), Pi.sub_apply,
    partition_sum e α (h.state s) hf, partition_sum e α (h.ref s) hf,
    ← Finset.sum_sub_distrib]
  rfl

theorem Data.estimate (h : Data m P d N e t X q r K C) (hf : ContDiff ℝ ∞ f)
    (hn : α.length ≤ N) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, Slice.weight P d α.length (α.count t) s *
      Exchange.size m (P.J s) (fun z => mixed e α ((f ∘ q s) - (f ∘ r s)) (X s z)) ≤
        L * P.F s :=
  (h.control hf hn).estimate (fun s => (Slice.positive _ _ _ _ s).le)
    (fun s => (smooth e α ((hf.comp (h.state s)).sub (hf.comp (h.ref s)))).continuous.comp
      (h.cont s))

/-- Each term left after subtracting the principal term has no block
of length N. We use this fact before removing the factor J. -/
theorem Data.rest_control (h : Data m P d N e t X q r K C) (hf : ContDiff ℝ ∞ f)
    (ha : 0 < α.length) (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ)) :
    Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (1/10))
      (fun s z => remainder e α ha f (q s) (X s z) - remainder e α ha f (r s) (X s z)) := by
  have hw (s : T) := (Selection.adjusted_pos P d N (α.count t) (1/10) s).le
  have base : Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (1/10))
      (magnitude e X q r []) := by
    have b := Selection.lower_order (p := α.count t) h.bounds {[]} (Finset.singleton_nonempty _)
      h.dim htop (by simp) (by simp) (by
        intro i hi
        rw [Finset.mem_singleton.mp hi]
        exact ha.trans_eq hn)
    simpa only [Finset.prod_singleton] using b
  have total := Control.sum (m := m) (P := Selection.flat P) (rest ha) (term e α f X q r) hw (by
    intro c hc
    refine h.contract hf hn.le c hw base ?_
    intro S hS
    have hb := subset_orders α t c S
    refine Selection.lower_order (h.factors (block α c)) S hS h.dim htop
      (hb.1.trans (hn.le.trans (Nat.le_succ _))) (hb.2.trans (Nat.le_succ _)) ?_
    intro i _
    have hi := ((rest_orders α ha hc).2 i).2
    omega)
  refine total.of_eq ?_
  intro s z
  unfold remainder
  rw [← Finset.sum_sub_distrib]
  rfl

end
end Cusp.Composition

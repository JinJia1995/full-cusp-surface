import MHDFourCusp.DifferenceJets

/-!
# A tame pointwise estimate for every spatial commutator

A product has total order at most k+1. At least one of the factors
then has order at most (k+1)/2. We expand the difference of the two
products so that the undifferenced factor is either of this lower
order or is evaluated at the reference field. A factor of order k
in the difference can meet only a factor of order zero or one.
In the latter case we use the first derivative bound G and keep
the polynomial loss confined to derivatives of order below k.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology
open PressureWord (step jet jet_cons jet_smooth step_smooth terms)
open scoped ContDiff

variable {K : Set State} {k P a b n : ℕ} {L A B : ℝ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace JetEstimate

/-- Quantifying over these samples keeps all constants uniform in
both solutions, the evaluation point, ε and the first derivative bound. -/
structure Sample (K : Set State) (k P : ℕ) (L : ℝ) where
  U : Divergence.Field
  V : Divergence.Field
  x : Point
  ε : ℝ
  G : ℝ
  data : JetInput K k P L U V x ε G

namespace Sample
variable (s : Sample K k P L)

def R : ℝ := (s.ε ^ P)⁻¹
def lo := lowSize k (s.U-s.V) s.x
def hi := topSize k (s.U-s.V) s.x

theorem one_le_R : 1 ≤ s.R := by
  have h := s.data.pos
  exact one_le_inv₀ (pow_pos h _) |>.mpr (pow_le_one₀ h.le s.data.small)

theorem R_nonneg : 0 ≤ s.R := zero_le_one.trans s.one_le_R
theorem lo_nonneg : 0 ≤ s.lo := lowSize_nonneg _ _ _
theorem hi_nonneg : 0 ≤ s.hi := topSize_nonneg _ _ _

/-- The multiplier of the order k difference is zero below k, is
one at k, and becomes G at total order k+1. -/
def factor (n : ℕ) : ℝ := if n = k then 1 else if n = k+1 then s.G else 0
def cost (n : ℕ) : ℝ := s.R^n * s.lo + s.factor n * s.hi

theorem factor_nonneg (n : ℕ) : 0 ≤ s.factor n := by
  unfold factor
  split_ifs <;> first | exact zero_le_one | exact le_rfl | exact s.data.gnonneg

theorem cost_nonneg (n : ℕ) : 0 ≤ s.cost n :=
  add_nonneg (mul_nonneg (pow_nonneg s.R_nonneg _) s.lo_nonneg)
    (mul_nonneg (s.factor_nonneg _) s.hi_nonneg)

theorem lo_le_cost (n : ℕ) : s.lo ≤ s.cost n := by
  exact (le_mul_of_one_le_left s.lo_nonneg (one_le_pow₀ s.one_le_R)).trans
    (le_add_of_nonneg_right (mul_nonneg (s.factor_nonneg _) s.hi_nonneg))

theorem hi_le_cost : s.hi ≤ s.cost k := by
  rw [cost,factor,if_pos rfl,one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg s.R_nonneg _) s.lo_nonneg)

/-- The bound on y is used twice. For lower derivatives we pay a
power R^b. At top order we use G whenever b = 1. -/
theorem cost_mul (hab : a+b ≤ k+1) {y : ℝ} (hy : y ≤ B * s.R^b)
    (hg : b = 1 → y ≤ B * s.G) (hB : 0 ≤ B) :
    s.cost a * y ≤ B * s.cost (a+b) := by
  have ht : s.factor a * y ≤ B * s.factor (a+b) := by
    by_cases hb : b = 0
    · subst b
      rw [pow_zero,mul_one] at hy
      simpa only [Nat.add_zero,mul_comm B] using
        mul_le_mul_of_nonneg_left hy (s.factor_nonneg a)
    by_cases ha : a = k
    · have e : b = 1 := by omega
      subst a b
      simpa [factor] using hg rfl
    have hz : s.factor a = 0 := by
      simp only [factor,if_neg ha,if_neg (show a ≠ k+1 by omega)]
    rw [hz,zero_mul]
    exact mul_nonneg hB (s.factor_nonneg _)
  unfold cost
  rw [add_mul,mul_add]
  apply add_le_add
  · calc
      _ ≤ s.R^a * s.lo * (B * s.R^b) :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg (pow_nonneg s.R_nonneg _) s.lo_nonneg)
      _ = _ := by rw [pow_add]; ring
  · calc
      _ = s.factor a * y * s.hi := by ring
      _ ≤ B * s.factor (a+b) * s.hi := mul_le_mul_of_nonneg_right ht s.hi_nonneg
      _ = _ := mul_assoc _ _ _

end Sample

/-- Bounds for a pair of expressions homogeneous in derivative order.
The first two rows control undifferenced factors. The next two are
the sharper bounds used when a first derivative multiplies a top jet. -/
structure Pair (s : Sample K k P L) (n : ℕ) (A : ℝ) (u v : E) : Prop where
  ref : ‖v‖ ≤ A * s.R^n
  low : n ≤ (k+1)/2 → ‖u‖ ≤ A * s.R^n
  grad : n = 1 → ‖u‖ ≤ A * s.G
  gradRef : n = 1 → ‖v‖ ≤ A * s.G
  diff : ‖u-v‖ ≤ A * s.cost n

namespace Pair
variable {s : Sample K k P L} {u v w z : E}

omit [NormedSpace ℝ E] in
theorem add (h : Pair s n A u v) (g : Pair s n B w z) :
    Pair s n (A+B) (u+w) (v+z) := by
  constructor
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.ref g.ref)
  · intro hn
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.low hn) (g.low hn))
  · intro hn
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.grad hn) (g.grad hn))
  · intro hn
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.gradRef hn) (g.gradRef hn))
  · rw [show u+w-(v+z) = (u-v)+(w-z) by abel, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h.diff g.diff)

omit [NormedSpace ℝ E] in
theorem zero (s : Sample K k P L) (n : ℕ) : Pair s n 0 (0:E) 0 := by
  constructor <;> simp

private theorem usual {f : E →L[ℝ] F}
    (hf : ‖f‖ ≤ A * s.R^a) (hu : ‖u‖ ≤ B * s.R^b) (hAB : 0 ≤ A*B) :
    ‖f u‖ ≤ (A*B+A*B) * s.R^(a+b) := by
  calc
    _ ≤ ‖f‖ * ‖u‖ := f.le_opNorm _
    _ ≤ (A*s.R^a)*(B*s.R^b) := mul_le_mul hf hu (norm_nonneg _) ((norm_nonneg _).trans hf)
    _ = (A*B)*s.R^(a+b) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hAB)
      (pow_nonneg s.R_nonneg _)

private theorem first {f : E →L[ℝ] F} (he : a+b = 1)
    (hf : a = 0 → ‖f‖ ≤ A * s.R^a) (hu : b = 0 → ‖u‖ ≤ B * s.R^b)
    (hf' : a = 1 → ‖f‖ ≤ A * s.G) (hu' : b = 1 → ‖u‖ ≤ B * s.G)
    (hAB : 0 ≤ A*B) : ‖f u‖ ≤ (A*B+A*B) * s.G := by
  refine (f.le_opNorm u).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hAB) s.data.gnonneg))
  rcases (show a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h := hf rfl
    rw [pow_zero,mul_one] at h
    rw [mul_assoc]
    exact mul_le_mul h (hu' rfl) (norm_nonneg _) ((norm_nonneg _).trans h)
  · have h := hu rfl
    rw [pow_zero,mul_one] at h
    rw [mul_right_comm]
    exact mul_le_mul (hf' rfl) h (norm_nonneg _) ((norm_nonneg _).trans (hf' rfl))

private theorem times {p q : ℝ} (hab : a+b ≤ k+1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : p ≤ A * s.cost a) (hq : q ≤ B * s.R^b) (h0 : 0 ≤ q)
    (hg : b = 1 → q ≤ B * s.G) : p*q ≤ A*B*s.cost (a+b) := by
  refine (mul_le_mul_of_nonneg_right hp h0).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.cost_mul hab hq hg hB) hA

theorem apply {f g : E →L[ℝ] F} (hf : Pair s a A f g) (hu : Pair s b B u v)
    (hab : a+b ≤ k+1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Pair s (a+b) (A*B+A*B) (f u) (g v) := by
  have hAB := mul_nonneg hA hB
  constructor
  · exact usual hf.ref hu.ref hAB
  · intro h
    exact usual (hf.low (by omega)) (hu.low (by omega)) hAB
  · intro h
    exact first h (fun _ => hf.low (by omega)) (fun _ => hu.low (by omega))
      hf.grad hu.grad hAB
  · intro h
    exact first h (fun _ => hf.ref) (fun _ => hu.ref) hf.gradRef hu.gradRef hAB
  · rw [add_mul]
    have hd {p q : ℝ} (hp : p ≤ B*s.cost b) (hq : q ≤ A*s.R^a) (h0 : 0 ≤ q)
        (hg : a=1 → q ≤ A*s.G) : q*p ≤ A*B*s.cost (a+b) := by
      rw [mul_comm q p,mul_comm A B,Nat.add_comm a b]
      exact times (by omega) hB hA hp hq h0 hg
    by_cases ha : a ≤ (k+1)/2
    · rw [show f u - g v = f (u-v) + (f-g) v by
        rw [map_sub,ContinuousLinearMap.sub_apply]; abel]
      exact (norm_add_le _ _).trans (add_le_add
        ((f.le_opNorm _).trans (hd hu.diff (hf.low ha) (norm_nonneg _) hf.grad))
        (((f-g).le_opNorm _).trans (times hab hA hB hf.diff hu.ref
          (norm_nonneg _) hu.gradRef)))
    · have hb : b ≤ (k+1)/2 := by omega
      rw [show f u - g v = g (u-v) + (f-g) u by
        rw [map_sub,ContinuousLinearMap.sub_apply]; abel]
      exact (norm_add_le _ _).trans (add_le_add
        ((g.le_opNorm _).trans (hd hu.diff hf.ref (norm_nonneg _) hf.gradRef))
        (((f-g).le_opNorm _).trans (times hab hA hB hf.diff (hu.low hb)
          (norm_nonneg _) hu.grad)))

end Pair

/-- A common constant for all choices of fields, point, ε and G. -/
def Uniform (n : ℕ) (u v : Sample K k P L → E) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ s, Pair s n A (u s) (v s)

namespace Uniform
variable {u v w z : Sample K k P L → E}

omit [NormedSpace ℝ E] in
theorem congr (h : Uniform n u v) (hw : ∀ s, u s = w s) (hz : ∀ s, v s = z s) :
    Uniform n w z := by rwa [← funext hw,← funext hz]

omit [NormedSpace ℝ E] in
theorem add (h : Uniform n u v) (g : Uniform n w z) :
    Uniform n (fun s => u s + w s) (fun s => v s + z s) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := g
  exact ⟨A+B,add_nonneg hA hB,fun s => (ha s).add (hb s)⟩

theorem apply {f g : Sample K k P L → E →L[ℝ] F}
    (hf : Uniform a f g) (hu : Uniform b u v) (hab : a+b ≤ k+1) :
    Uniform (a+b) (fun s => f s (u s)) (fun s => g s (v s)) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hu
  exact ⟨A*B+A*B,by positivity,fun s => (ha s).apply (hb s) hab hA hB⟩

omit [NormedSpace ℝ E] in
theorem list {ι : Type} (l : List ι) (f g : ι → Sample K k P L → E)
    (h : ∀ i ∈ l, Uniform n (f i) (g i)) :
    Uniform n (fun s => (l.map (fun i => f i s)).sum)
      (fun s => (l.map (fun i => g i s)).sum) := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact ⟨0,le_rfl,fun s => Pair.zero s n⟩
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i (by simp)).add (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

omit [NormedSpace ℝ E] in
theorem three (f g : Fin 3 → Sample K k P L → E)
    (h : ∀ i, Uniform n (f i) (g i)) :
    Uniform n (fun s => ∑ i, f i s) (fun s => ∑ i, g i s) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end Uniform

variable {α : PressureWord.Word}

private theorem spatial_one {W : Divergence.Field} {x : Point} {G : ℝ}
    (hs : SpatialBound W x G) (hα : none ∉ α) (hn : α.length = 1) :
    ‖jet α W x‖ ≤ G := by
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hn
  cases i with
  | none => simp at hα
  | some i => exact hs i

private theorem ref_bound (hL : 0 ≤ L) (hα : none ∉ α) (h1 : 1 ≤ α.length)
    (hk : α.length ≤ k+1) (s : Sample K k P L) :
    ‖jet α s.V s.x‖ ≤ L*s.R^α.length := by
  obtain ⟨a,ha⟩ := spatial_word hα
  have h := s.data.reference _ h1 hk a
  rw [spaceJet,ha] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ s.one_le_R (by omega)) hL)

theorem states (P : ℕ) (hL : 0 ≤ L) (hα : none ∉ α) (h1 : 1 ≤ α.length)
    (hk : α.length ≤ k) : Uniform α.length
      (fun s : Sample K k P L => jet α s.U s.x)
      (fun s => jet α s.V s.x) := by
  refine ⟨L+1,by positivity,fun s => ?_⟩
  have hA : 1 ≤ L+1 := le_add_of_nonneg_left hL
  obtain ⟨a,ha⟩ := spatial_word hα
  have he : jet α s.U s.x - jet α s.V s.x = spaceJet a (s.U-s.V) s.x := by
    rw [spaceJet,ha,jet_sub s.data.us s.data.vs]
  have hr := ref_bound hL hα h1 (by omega) s
  constructor
  · exact hr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg s.R_nonneg _))
  · intro h
    have hb := s.data.bootstrap _ h a
    calc
      _ ≤ ‖jet α s.U s.x - jet α s.V s.x‖ + ‖jet α s.V s.x‖ :=
        by simpa using norm_add_le (jet α s.U s.x - jet α s.V s.x) (jet α s.V s.x)
      _ ≤ s.R^α.length + L*s.R^α.length := by
        rw [he]
        exact add_le_add (hb.trans (one_le_pow₀ s.one_le_R)) hr
      _ = _ := by ring
  · intro h
    exact (spatial_one s.data.gradU hα h).trans
      (le_mul_of_one_le_left s.data.gnonneg hA)
  · intro h
    exact (spatial_one s.data.gradV hα h).trans
      (le_mul_of_one_le_left s.data.gnonneg hA)
  · rw [he]
    refine le_trans ?_ (le_mul_of_one_le_left (s.cost_nonneg _) hA)
    refine (le_topSize a _ _).trans ?_
    rcases hk.eq_or_lt with heq | hlt
    · rw [heq]
      exact s.hi_le_cost
    · exact (topSize_le_lowSize hlt _ _).trans (s.lo_le_cost _)

theorem reference (P : ℕ) (hL : 0 ≤ L) (hα : none ∉ α) (hk : α.length = k+1)
    (h1 : 1 ≤ k) : Uniform α.length
      (fun s : Sample K k P L => jet α s.V s.x)
      (fun s => jet α s.V s.x) := by
  refine ⟨L,hL,fun s => ?_⟩
  have h := ref_bound hL hα (by omega) hk.le s
  refine ⟨h,fun _ => h,by omega,by omega,?_⟩
  rw [sub_self,norm_zero]
  exact mul_nonneg hL (s.cost_nonneg _)

theorem undifferentiated (P : ℕ) (L : ℝ) (hk : 1 ≤ k)
    (hK : IsCompact K) (hc : Convex ℝ K)
    {f : State → E} (hf : ∀ u ∈ K, ContDiffAt ℝ ∞ f u) :
    Uniform 0 (fun s : Sample K k P L => f (s.U s.x)) (fun s => f (s.V s.x)) := by
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn f K from fun u hu => (hf u hu).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ f) K from fun u hu =>
      ((hf u hu).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  let C := max 0 (max A B)
  have h0 : 0 ≤ C := le_max_left _ _
  have h1 : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,h0,fun s => ?_⟩
  constructor
  · rw [pow_zero,mul_one]
    exact (hA _ s.data.vK).trans h1
  · intro _
    rw [pow_zero,mul_one]
    exact (hA _ s.data.uK).trans h1
  · omega
  · omega
  · have h := hc.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => (hf u hu).differentiableAt (by simp))
      (fun u hu => (hB u hu).trans h2) s.data.vK s.data.uK
    exact h.trans (mul_le_mul_of_nonneg_left
      ((norm_le_lowSize hk (s.U-s.V) s.x).trans (s.lo_le_cost _)) h0)

theorem products {m : ℕ} {i : PressureWord.Index} {f : State → State →L[ℝ] E}
    (hL : 0 ≤ L) (ha : none ∉ α) (hi : i ≠ none)
    (hm : α.length+1 ≤ k+m) (hk : α.length ≤ k)
    (h : ∀ β : PressureWord.Word, none ∉ β → β.length ≤ α.length →
      Uniform β.length (fun s : Sample K k P L => jet β (f ∘ s.U) s.x)
        (fun s => jet β (f ∘ s.V) s.x)) :
    Uniform (α.length+1)
      (fun s : Sample K k P L => terms m α (f ∘ s.U) (step i s.U) s.x)
      (fun s => terms m α (f ∘ s.V) (step i s.V) s.x) := by
  refine Uniform.list (Commutator.splits m α)
    (fun p s => jet p.1 (f ∘ s.U) s.x (jet p.2 (step i s.U) s.x))
    (fun p s => jet p.1 (f ∘ s.V) s.x (jet p.2 (step i s.V) s.x)) ?_
  rintro ⟨β,γ⟩ hbg
  obtain ⟨hβ,hγ⟩ := spatial_split ha hbg
  obtain ⟨hmin,hsum⟩ := Commutator.order_of_split hbg
  have hγ' : none ∉ i::γ := by simpa [Ne.symm hi] using hγ
  have hv := states (K := K) (k := k) P hL hγ' (by simp) (by simp; omega)
  have hh := (h β hβ (by omega)).apply hv (by simp; omega)
  rw [List.length_cons,← add_assoc,hsum] at hh
  simp only [jet_cons] at hh
  exact hh

theorem chain_all {i : PressureWord.Index} {f : State → E}
    {q : Divergence.Field} {x : Point} (hq : ContDiffAt ℝ ∞ q x)
    (hf : ContDiffAt ℝ ∞ f (q x)) :
    jet (i::α) (f ∘ q) x =
      terms 0 α ((fderiv ℝ f) ∘ q) (step i q) x := by
  rw [PressureWord.chain hq hf (List.cons_ne_nil _ _), PressureWord.separate, jet_cons]
  rfl

/-- The composition estimate is uniform in each ordered spatial word.
Induction is over its order, so it applies to all subwords in the
Leibniz rule, including those acting on the derivative of f. -/
theorem composition (P : ℕ) (hL : 0 ≤ L) (hk : 1 ≤ k) (hK : IsCompact K)
    (hc : Convex ℝ K) {f : State → E} (hf : ∀ u ∈ K, ContDiffAt ℝ ∞ f u)
    (ha : none ∉ α) (hn : α.length ≤ n) (hnk : n ≤ k) :
    Uniform α.length (fun s : Sample K k P L => jet α (f ∘ s.U) s.x)
      (fun s => jet α (f ∘ s.V) s.x) := by
  induction n generalizing E α with
  | zero =>
    have he : α = [] := List.length_eq_zero_iff.mp (by omega)
    subst α
    exact undifferentiated P L hk hK hc hf
  | succ n ih =>
    cases α with
    | nil => exact undifferentiated P L hk hK hc hf
    | cons i β =>
      have hi : i ≠ none := fun h => ha (by simp [h])
      have hb : none ∉ β := fun h => ha (List.mem_cons_of_mem _ h)
      have hd (u) (hu : u ∈ K) : ContDiffAt ℝ ∞ (fderiv ℝ f) u :=
        (hf u hu).fderiv_right (by simp)
      rw [List.length_cons] at hn
      have h := products (m := 0) (f := fderiv ℝ f) (P := P) (K := K) (k := k)
        hL hb hi (by omega) (by omega) (fun γ hg hs => ih hd hg (by omega) (by omega))
      exact h.congr (fun s => (chain_all s.data.us (hf _ s.data.uK)).symm)
        (fun s => (chain_all s.data.vs (hf _ s.data.vK)).symm)

theorem sources (P : ℕ) (hL : 0 ≤ L) (hk : 1 ≤ k) (hK : IsCompact K)
    (hc : Convex ℝ K) (ho : K ⊆ Ω) (ha : none ∉ α) (he : α.length = k) :
    Uniform (k+1)
      (fun s : Sample K k P L => ∑ j, source α s.U s.V j s.x)
      (fun s => ∑ j, source α s.V s.V j s.x) := by
  refine Uniform.three (fun j s => source α s.U s.V j s.x)
    (fun j s => source α s.V s.V j s.x) ?_
  intro j
  have hf (u) (hu : u ∈ K) := symbol_smooth j (ho hu)
  have h := products (m := 1) (f := symbol j) (P := P) (K := K) (k := k)
    hL ha (show some j ≠ none by simp) (by omega) he.le
    (fun β hb hn => composition P hL hk hK hc hf hb hn he.le)
  have h0 := undifferentiated P L hk hK hc hf
  have h1 := reference (K := K) (k := k) (α := some j :: α) P hL
    (by simp [ha]) (by simp [he]) hk
  have g := h0.apply h1 (by simp [he])
  rw [he] at h
  rw [zero_add,List.length_cons,he] at g
  exact h.add g

theorem one_word (P : ℕ) (hL : 0 ≤ L) (hk : 1 ≤ k) (hK : IsCompact K)
    (hc : Convex ℝ K) (ho : K ⊆ Ω) (a : Word k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Sample K k P L,
      ‖forcing s.U (spaceJet a (s.U-s.V)) s.x‖ ≤ C * s.cost (k+1) := by
  let α := (List.ofFn a).map some
  have ha : none ∉ α := by simp [α]
  have he : α.length = k := by simp [α]
  obtain ⟨C,hC,h⟩ := sources P hL hk hK hc ho ha he
  refine ⟨C,hC,fun s => ?_⟩
  unfold spaceJet
  rw [equation s.data.us s.data.vs s.data.eqU s.data.eqV, norm_sub_rev]
  exact (h s).diff

end JetEstimate

open JetEstimate (Sample)

/-- The polynomial loss is absent from the top-order term. There is
no lower bound on G in terms of ε. -/
theorem forcing_tame (hK : IsCompact K) (hc : Convex ℝ K) (ho : K ⊆ Ω)
    (hk : 1 ≤ k) (P : ℕ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U V : Divergence.Field} {x : Point} {ε G : ℝ},
      JetInput K k P L U V x ε G → ∀ α : Word k,
      ‖forcing U (spaceJet α (U-V)) x‖ ≤ C*G*topSize k (U-V) x +
        C*(ε^(P*(k+1)))⁻¹*lowSize k (U-V) x := by
  choose A hA h using JetEstimate.one_word P hL hk hK hc ho
  let C := (∑ α, A α) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun α _ => hA α)) zero_lt_one
  refine ⟨C,hC,?_⟩
  intro U V x ε G hd α
  let s : Sample K k P L := ⟨U,V,x,ε,G,hd⟩
  have hle : A α ≤ C :=
    (Finset.single_le_sum (f := A) (fun a _ => hA a) (Finset.mem_univ α)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ((h α s).trans (mul_le_mul_of_nonneg_right hle (s.cost_nonneg _))).trans_eq ?_
  rw [Sample.cost,Sample.factor,if_neg (by omega),if_pos rfl,Sample.R,inv_pow,← pow_mul]
  change C * ((ε^(P*(k+1)))⁻¹ * lowSize k (U-V) x + G*topSize k (U-V) x) = _
  ring

end MHDFourCusp.MHD.CartesianEnergy


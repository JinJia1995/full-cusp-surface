import MHDFourCusp.PlaneRays

/-!
# The weak factor in the transport equations

Fix a family i whose wave may be large. In the equation of every j ≠ i
each term has a wave of a family different from i and at least one more
wave. Spatial differentiation preserves this fact. It also propagates
to the time derivatives in the incoming chart. In this way one can
gain powers of the amplitude directly on the nonlinear characteristics.
-/

set_option autoImplicit false
namespace MHDFourCusp.Entry
open Filter Set Topology Wall MHD
open scoped ContDiff
noncomputable section

/-- There is one distinguished weak factor. The integer d counts the
remaining wave factors and n is the strict upper bound on spatial orders. -/
inductive Marked (i : Family) : ℕ → ℕ → Expr State → Prop where
  | wave {n k : ℕ} {j : Family} (hne : j ≠ i) (hk : k < n) :
      Marked i n 0 (spatial mhd j k)
  | zero (n d : ℕ) : Marked i n d 0
  | add {n d : ℕ} {f g} : Marked i n d f → Marked i n d g → Marked i n d (f + g)
  | mul {n d e : ℕ} {f g} : Marked i n d f → Jet mhd n e g → Marked i n (d+e) (f*g)
  | weaken {n d m k : ℕ} {f} : Marked i n d f → n ≤ m → k ≤ d → Marked i m k f
  | congr {n d : ℕ} {f g} : Marked i n d f →
      (∀ U p, Regular mhd U p → f U p = g U p) → Marked i n d g

variable {i j : Family} {n m d e : ℕ} {f g : Expr State} {K : Set State}

namespace Marked

theorem ordinary (h : Marked i n d f) : Jet mhd n (d+1) f := by
  induction h with
  | wave _ hk => exact Jet.wave _ hk
  | zero => exact Jet.zero _ _
  | add _ _ a b => exact a.add b
  | mul _ k a => exact (a.mul k).weaken le_rfl (by omega)
  | weaken _ a b ih => exact ih.weaken a (Nat.succ_le_succ b)
  | congr _ eq ih => exact ih.congr eq

theorem left (h : Marked i n d g) (k : Jet mhd n e f) : Marked i n (d+e) (f*g) := by
  rw [mul_comm]
  exact h.mul k

theorem neg (h : Marked i n d f) : Marked i n d (-f) := by
  have k : Jet mhd n 0 (coeff (fun _ => -1)) := .coefficient _ fun _ _ => contDiffAt_const
  exact (h.left k).congr fun U p _ => neg_one_mul (f U p)

theorem sub (h : Marked i n d f) (k : Marked i n d g) : Marked i n d (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem sum (s : Finset Family) (F : Family → Expr State)
    (h : ∀ j ∈ s, Marked i n d (F j)) : Marked i n d (∑ j ∈ s, F j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _ _
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem bound (h : Marked i n d f) (hc : IsCompact K) (ho : K ⊆ oblique) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U p, Regular mhd U p → U p ∈ K →
      ∀ r s : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ s →
        (∀ j k, k < n → |spatial mhd j k U p| ≤ r) →
        (∀ j, j ≠ i → ∀ k, k < n → |spatial mhd j k U p| ≤ s) →
          |f U p| ≤ C * s * r^d := by
  induction h with
  | wave hne hk =>
    exact ⟨1,zero_le_one,fun _ _ _ _ _ _ _ _ _ _ hw =>
      by rw [one_mul,pow_zero,mul_one]; exact hw _ hne _ hk⟩
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ _ _ _ _ _ _ _ => by simp⟩
  | @add n d f g _ _ ih jh =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨B,hb,hB⟩ := jh
    refine ⟨A+B,add_nonneg ha hb,fun U p hp hk r s hr hr' hs h₁ h₂ => ?_⟩
    rw [add_mul,add_mul]
    exact (abs_add_le (f U p) (g U p)).trans
      (add_le_add (hA U p hp hk r s hr hr' hs h₁ h₂) (hB U p hp hk r s hr hr' hs h₁ h₂))
  | @mul n d e f g _ hg ih =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨B,hb,hB⟩ := hg.bound hc ho
    refine ⟨A*B,mul_nonneg ha hb,fun U p hp hk r s hr hr' hs h₁ h₂ => ?_⟩
    change |f U p*g U p| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (hA U p hp hk r s hr hr' hs h₁ h₂) (hB U p hp hk r hr hr' h₁)
      (abs_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)
  | weaken _ hn hd ih =>
    obtain ⟨A,ha,hA⟩ := ih
    refine ⟨A,ha,fun U p hp hk r s hr hr' hs h₁ h₂ => ?_⟩
    exact (hA U p hp hk r s hr hr' hs (fun j k hl => h₁ j k (hl.trans_le hn))
      (fun j hj k hl => h₂ j hj k (hl.trans_le hn))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' hd) (mul_nonneg ha hs))
  | congr _ eq ih =>
    obtain ⟨A,ha,hA⟩ := ih
    refine ⟨A,ha,fun U p hp hk r s hr hr' hs h₁ h₂ => ?_⟩
    rw [← eq U p hp]
    exact hA U p hp hk r s hr hr' hs h₁ h₂

theorem derivative {Y : State → Point} (h : Marked i n d f)
    (hd : ∀ {r k g}, Jet mhd r k g → Jet mhd (r+1) k (diff Y g))
    (hw : ∀ j, j ≠ i → ∀ k, Marked i (k+2) 0 (diff Y (spatial mhd j k))) :
    Marked i (n+1) d (diff Y f) := by
  induction h with
  | wave hne hk => exact (hw _ hne _).weaken (by omega) le_rfl
  | zero =>
    apply (Marked.zero _ _).congr
    intro U p _
    simp [diff]
  | add hf hg ih jh =>
    exact (ih.add jh).congr fun _ _ hp =>
      (diff_add Y hf.ordinary.smooth hg.ordinary.smooth hp).symm
  | mul hf hg ih =>
    exact ((ih.mul (hg.weaken (Nat.le_succ _) le_rfl)).add
      ((hf.weaken (Nat.le_succ _) le_rfl).mul (hd hg))).congr fun _ _ hp =>
      (diff_mul Y hf.ordinary.smooth hg.smooth hp).symm
  | weaken _ hn hd ih => exact ih.weaken (Nat.succ_le_succ hn) hd
  | congr _ h ih => exact ih.congr fun _ _ hp => diff_congr Y h hp

theorem space (h : Marked i n d f) : Marked i (n+1) d (dx f) :=
  h.derivative (Y := fun _ => (0,1)) (fun k => k.dx)
    fun _ hne k => Marked.wave hne (Nat.lt_succ_self (k+1))

theorem source (hne : j ≠ i) : Marked i 1 1 (D mhd j (w mhd j)) := by
  let A (k l : Family) := coeff (fun u => PlaneEquations.pair j u k l)
  have hw (k : Family) : Jet mhd 1 1 (w mhd k) := .wave k (by decide : 0 < 1)
  have hpair (k l : Family) (hkl : k < l) : Marked i 1 1 (A k l * w mhd k * w mhd l) := by
    have c : Jet mhd 1 0 (A k l) :=
      .coefficient _ fun _ hu => PlaneEquations.pair_smooth j k l hu
    by_cases hk : k = i
    · have e : l ≠ i := hk ▸ hkl.ne'
      exact (Marked.wave e (by decide : 0 < 1)).left (c.mul (hw k))
    · exact ((Marked.wave hk (by decide : 0 < 1)).left c).mul (hw l)
  have flux : Marked i 1 1 (∑ k, ∑ l with k < l, A k l * w mhd k * w mhd l) :=
    Marked.sum _ _ fun k _ => Marked.sum _ _ fun l hl => hpair k l (Finset.mem_filter.mp hl).2
  have hd : Jet mhd 1 1 (dx (coeff (mhd.c j))) :=
    diff_coeff (Y := fun _ => (0,1)) (fun _ _ => contDiffAt_const) _ (mhd.speed j)
  apply (flux.sub ((Marked.wave hne (by decide : 0 < 1)).left hd)).congr
  intro U p h
  have cons := Interaction.conservation_pairs (h.smooth.of_le (m := 2) (by decide))
    ((mhd.row j _ h.mem).differentiableAt (by simp)) (h.near.mono fun _ hq => hq.pde)
    (h.near.mono fun _ hq => mhd.left j _ hq.mem)
    (fun k => mhd.r k (U p)) (fun k => mhd.c k (U p)) (fun k => w mhd k U p)
    h.expand (fun k => mhd.right k _ h.mem)
  have hm := diff_mul (fun _ => (0,1)) (smooth_coeff (S := mhd) (mhd.speed j)) (hw j).smooth h
  change _ + dx (coeff (mhd.c j) * w mhd j) U p =
    ∑ k, ∑ l with k < l, A k l U p * w mhd k U p * w mhd l U p at cons
  change dx _ U p = dx _ U p * _ + _ * dx _ U p at hm
  simp only [Pi.sub_apply,Pi.mul_apply,Finset.sum_apply]
  rw [← cons,hm,D_eq]
  simp only [spatial,w,coeff]
  ring

theorem exterior (hne : j ≠ i) (k : ℕ) :
    Marked i (k+1) 1 (D mhd j (spatial mhd j k)) := by
  induction k with
  | zero => exact source hne
  | succ k ih =>
    have hd : Jet mhd 1 1 (dx (coeff (mhd.c j))) :=
      diff_coeff (Y := fun _ => (0,1)) (fun _ _ => contDiffAt_const) _ (mhd.speed j)
    have hw : Marked i (k+2) 0 (spatial mhd j (k+1)) := .wave hne (Nat.lt_succ_self _)
    apply (ih.space.sub (hw.left (hd.weaken (by omega : 1 ≤ k+2) le_rfl))).congr
    exact fun _ _ hp => (commute j (smooth_spatial mhd j k) hp).symm

theorem along (h : Marked i n d f) (l : Family) : Marked i (n+1) d (D mhd l f) := by
  apply h.derivative (Y := direction mhd l) (fun k => k.D l)
  intro j hj k
  have hg : Jet mhd (k+2) 0 (coeff (gap mhd l j)) := .coefficient _ (gap_smooth mhd l j)
  have hd := (exterior hj k).weaken (Nat.le_succ _) (Nat.zero_le _)
  exact (hd.add ((Marked.wave hj (Nat.lt_succ_self (k+1))).left hg)).congr
    fun U p _ => (D_split mhd l j _ U p).symm

theorem incoming (hne : j ≠ i) (m : ℕ) :
    Marked i (m+1) 0 (transport mhd i j m) := by
  induction m with
  | zero => exact Marked.wave hne (by decide : 0 < 1)
  | succ m ih => exact ih.along i

end Marked

def All (U : Wall.Field State) (N : ℕ) (p : Point) (r : ℝ) :=
  ∀ j k, k ≤ N → |spatial mhd j k U p| ≤ r

def Others (i : Family) (U : Wall.Field State) (N : ℕ) (p : Point) (s : ℝ) :=
  ∀ j, j ≠ i → ∀ k, k ≤ N → |spatial mhd j k U p| ≤ s

/-- A single bound for the ordinary, exterior and incoming equations. -/
structure Costs (K : Set State) (N : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  source : ∀ U p, Regular mhd U p → U p ∈ K → ∀ r, 0 ≤ r → r ≤ 1 → All U N p r →
    ∀ j m, m ≤ N → |D mhd j (spatial mhd j m) U p| ≤ C*r^2
  speed : ∀ U p, Regular mhd U p → U p ∈ K → ∀ r, 0 ≤ r → r ≤ 1 → All U N p r →
    ∀ i, |dx (coeff (mhd.c i)) U p| ≤ C*r
  weak : ∀ U p, Regular mhd U p → U p ∈ K → ∀ r, 0 ≤ r → r ≤ 1 → All U N p r →
    ∀ i s, 0 ≤ s → Others i U N p s → ∀ j, j ≠ i → ∀ m, m ≤ N →
      |D mhd j (spatial mhd j m) U p| ≤ C*s*r ∧
      |transport mhd i j m U p| ≤ C*s

theorem costs (N : ℕ) (hc : IsCompact K) (ho : K ⊆ oblique) : ∃ C, Costs K N C := by
  let I := Family × Fin (N+1)
  let J := {x : Family × I // x.2.1 ≠ x.1}
  choose A ha hA using fun x : I => (exterior_source mhd x.1 x.2.val).bound hc ho
  choose B hb hB using fun i =>
    (diff_coeff (S := mhd) (Y := fun _ => (0,1))
      (fun _ _ => contDiffAt_const) _ (mhd.speed i)).bound hc ho
  choose E he hE using fun x : J => (Marked.exterior x.2 x.1.2.2.val).bound hc ho
  choose F hf hF using fun x : J => (Marked.incoming x.2 x.1.2.2.val).bound hc ho
  obtain ⟨a,ba⟩ := Finite.exists_le A
  obtain ⟨b,bb⟩ := Finite.exists_le B
  obtain ⟨e,be⟩ := Finite.exists_le E
  obtain ⟨f,bf⟩ := Finite.exists_le F
  let C := max (max a b) (max (max e f) 1)
  have ca (x) : A x ≤ C := (ba x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have cb (x) : B x ≤ C := (bb x).trans ((le_max_right _ _).trans (le_max_left _ _))
  have ce (x) : E x ≤ C :=
    (be x).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have cf (x) : F x ≤ C :=
    (bf x).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨C,zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _)),?_,?_,?_⟩
  · intro U p hp hk r hr hr' hw j m hm
    let x : I := (j,⟨m,Nat.lt_succ_of_le hm⟩)
    exact (hA x U p hp hk r hr hr' (fun l k h => hw l k
      ((Nat.le_of_lt_succ h).trans hm))).trans (mul_le_mul_of_nonneg_right (ca x) (sq_nonneg _))
  · intro U p hp hk r hr hr' hw i
    have h := hB i U p hp hk r hr hr' (fun j k h => hw j k (by omega))
    rw [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (cb i) hr)
  · intro U p hp hk r hr hr' hw i s hs hw' j hne m hm
    let x : J := ⟨(i,j,⟨m,Nat.lt_succ_of_le hm⟩),hne⟩
    have h₁ : ∀ l k, k < x.1.2.2.val+1 → |spatial mhd l k U p| ≤ r :=
      fun l k h => hw l k ((Nat.le_of_lt_succ h).trans hm)
    have h₂ : ∀ l, l ≠ x.1.1 → ∀ k, k < x.1.2.2.val+1 → |spatial mhd l k U p| ≤ s :=
      fun l hl k h => hw' l hl k ((Nat.le_of_lt_succ h).trans hm)
    have h := hE x U p hp hk r s hr hr' hs h₁ h₂
    have k := hF x U p hp hk r s hr hr' hs h₁ h₂
    rw [pow_one] at h
    rw [pow_zero,mul_one] at k
    exact ⟨h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ce x) hs) hr),
      k.trans (mul_le_mul_of_nonneg_right (cf x) hs)⟩

end
end MHDFourCusp.Entry


import EntryTransfer

/-!
# Spatial commutators on a regular region

The undifferentiated coefficient times the last derivative of the
field cancels in the commutator. Thus a word of length m needs only
m-1 further derivatives of the field. The coefficient may use all m.
-/
namespace Cusp.Reg
open Cusp.Entry Cusp.Chain Filter Set
open scoped ContDiff Topology
noncomputable section

variable {I κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def remTerm (e : κ → D) (α : List κ) (A : D → E →L[ℝ] E) (g : D → E) (z : D) :=
  mixed e α (fun p => A p (g p)) z - A z (mixed e α g z)

theorem rem_add_at (e : κ → D) (α : List κ) {f g : D → E} {z : D}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    mixed e α (fun p => f p + g p) z = mixed e α f z + mixed e α g z := by
  induction α generalizing f g with
  | nil => rfl
  | cons j α ih =>
    rw [mixed_cons,mixed_cons,mixed_cons,
      (Germ.mixed_eventuallyEq e α (add_dir e j hf hg)).eq_of_nhds.symm]
    exact ih (dir_smooth e j hf) (dir_smooth e j hg)

theorem rem_cons (e : κ → D) (j : κ) (α : List κ)
    {A : D → E →L[ℝ] E} {g : D → E} {z : D}
    (ha : ContDiffAt ℝ ∞ A z) (hg : ContDiffAt ℝ ∞ g z) :
    remTerm e (j::α) A g z = remTerm e α A (directional e j g) z +
      mixed e α (fun p => directional e j A p (g p)) z := by
  unfold remTerm
  rw [mixed_cons,mixed_cons,
    (Germ.mixed_eventuallyEq e α (apply_dir e j ha hg)).eq_of_nhds.symm,
    rem_add_at e α (ha.clm_apply (dir_smooth e j hg)) ((dir_smooth e j ha).clm_apply hg)]
  abel

theorem rem_nil (e : κ → D) (A : D → E →L[ℝ] E) (g : D → E) (z : D) :
    remTerm e [] A g z = 0 :=
  sub_self _

variable [DecidableEq κ] {K n p : ℕ} {x : I → D} {δ : I → ℝ}
  {A B : I → D → E →L[ℝ] E} {g h : I → D → E}
  {e : κ → D} {t : κ} {α : List κ}

/-- The order already spent on g increases each time the derivative
falls on g rather than on the coefficient. -/
theorem rem_order
    (ha : Jet e t x x δ K 0 α.length 0 A B)
    (hg : Jet e t x x δ K p (α.length-1) 0 g h)
    (hn : p+α.length ≤ 2*K+1) (ht : t ∉ α) :
    Control δ K (p+α.length) (fun i => remTerm e α (A i) (g i) (x i))
      (fun i => remTerm e α (B i) (h i) (x i)) := by
  induction α generalizing p g h with
  | nil =>
    refine ⟨0,le_rfl,fun i => ?_⟩
    simp [rem_nil]
  | cons j β ih =>
    have hj : j ≠ t := by rintro rfl; exact ht List.mem_cons_self
    have hβ : t ∉ β := fun hb => ht (List.mem_cons_of_mem _ hb)
    have hfee : fee t j ≤ 0 := by simp [fee,hj]
    rw [List.length_cons] at ha hg hn ⊢
    rw [Nat.add_sub_cancel] at hg
    have hd : Jet e t x x δ K 1 β.length 0
        (fun i => directional e j (A i)) (fun i => directional e j (B i)) :=
      (ha.dir j hfee).weaken le_rfl le_rfl (Nat.zero_le _)
    have bulk := (hd.apply hg (by omega)).bound β le_rfl
      (List.count_eq_zero_of_not_mem hβ).le
    rw [show 1+p+β.length = p+(β.length+1) by omega] at bulk
    have tail : Control δ K (p+(β.length+1))
        (fun i => remTerm e β (A i) (directional e j (g i)) (x i))
        (fun i => remTerm e β (B i) (directional e j (h i)) (x i)) := by
      cases β with
      | nil =>
        refine ⟨0,le_rfl,fun i => ?_⟩
        simp [rem_nil]
      | cons k γ =>
        rw [show p+((k::γ).length+1) = p+1+(k::γ).length by omega]
        exact ih (ha.weaken le_rfl (Nat.le_succ _) le_rfl)
          ((hg.dir j hfee).weaken le_rfl le_rfl (Nat.zero_le _)) (by omega) hβ
    have split (U : I → D → E →L[ℝ] E) (v : I → D → E)
        (hU : ∀ i, ContDiffAt ℝ ∞ (U i) (x i))
        (hv : ∀ i, ContDiffAt ℝ ∞ (v i) (x i)) :
        (fun i => remTerm e (j::β) (U i) (v i) (x i)) =
        (fun i => remTerm e β (U i) (directional e j (v i)) (x i) +
          mixed e β (fun z => directional e j (U i) z (v i z)) (x i)) :=
      funext fun i => rem_cons e j β (hU i) (hv i)
    rw [split A g ha.left hg.left, split B h ha.right hg.right]
    exact tail.add bulk

theorem rem_control
    (ha : Jet e t x x δ (K+1) 0 (n+1) 0 A B)
    (hg : Jet e t x x δ (K+1) 1 n 0 g h)
    (hn : n ≤ 2*K+1) (hα : α.length ≤ n+1) (ht : t ∉ α) :
    Control δ (K+1) (1+α.length) (fun i => remTerm e α (A i) (g i) (x i))
      (fun i => remTerm e α (B i) (h i) (x i)) :=
  rem_order (ha.weaken le_rfl hα le_rfl) (hg.weaken le_rfl (by omega) le_rfl)
    (by omega) ht

end
end Cusp.Reg

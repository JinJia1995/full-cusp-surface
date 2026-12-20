import EntryControl

/-!
# Comparison at a family of pairs of points

The order p already spent on the field and the remaining order n are
kept separate. The time budget m allows us to replace one occurrence
of the physical time derivative by the differential equation.
-/
namespace Cusp.Entry
open Set Filter Chain
open scoped ContDiff Topology
noncomputable section

variable {I κ D E F : Type*} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : κ → D} {t : κ} {x z : I → D} {δ : I → ℝ}
  {K p q n m : ℕ} {u v : I → D → E}

structure Jet (e : κ → D) (t : κ) (x z : I → D) (δ : I → ℝ) (K p n m : ℕ)
    (u v : I → D → E) : Prop where
  left : ∀ i, ContDiffAt ℝ ∞ (u i) (x i)
  right : ∀ i, ContDiffAt ℝ ∞ (v i) (z i)
  bound : ∀ α : List κ, α.length ≤ n → α.count t ≤ m →
    Control δ K (p+α.length) (fun i => mixed e α (u i) (x i)) (fun i => mixed e α (v i) (z i))

omit [DecidableEq κ] in
theorem diff_near {f : D → E} {a : D} (h : ContDiffAt ℝ ∞ f a) :
    ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ f b :=
  ((h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
    (fun _ h' => h'.differentiableAt le_rfl)

omit [DecidableEq κ] in
theorem dir_smooth (e : κ → D) (j : κ) {f : D → E} {a : D} (h : ContDiffAt ℝ ∞ f a) :
    ContDiffAt ℝ ∞ (directional e j f) a :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Jet.value (h : Jet e t x z δ K p n m u v) :
    Control δ K p (fun i => u i (x i)) (fun i => v i (z i)) :=
  h.bound [] (Nat.zero_le _) (by simp)

theorem Jet.weaken {n' m' p' : ℕ} (h : Jet e t x z δ K p n m u v)
    (hp : p ≤ p') (hn : n' ≤ n) (hm : m' ≤ m) : Jet e t x z δ K p' n' m' u v :=
  ⟨h.left,h.right,fun α ha hb => (h.bound α (ha.trans hn) (hb.trans hm)).mono
    (Nat.add_le_add_right hp _)⟩

theorem Jet.congr {u' v' : I → D → E} (h : Jet e t x z δ K p n m u v)
    (hu : ∀ i, u i =ᶠ[𝓝 (x i)] u' i) (hv : ∀ i, v i =ᶠ[𝓝 (z i)] v' i) :
    Jet e t x z δ K p n m u' v' := by
  refine ⟨fun i => (h.left i).congr_of_eventuallyEq (hu i).symm,
    fun i => (h.right i).congr_of_eventuallyEq (hv i).symm,?_⟩
  intro α ha hb
  have he := h.bound α ha hb
  rw [show (fun i => mixed e α (u i) (x i)) = (fun i => mixed e α (u' i) (x i)) from
    funext fun i => (Germ.mixed_eventuallyEq e α (hu i)).eq_of_nhds,
    show (fun i => mixed e α (v i) (z i)) = (fun i => mixed e α (v' i) (z i)) from
    funext fun i => (Germ.mixed_eventuallyEq e α (hv i)).eq_of_nhds] at he
  exact he

theorem jet_zero (hu : ∀ i, ContDiffAt ℝ ∞ (u i) (x i))
    (hv : ∀ i, ContDiffAt ℝ ∞ (v i) (z i))
    (h : Control δ K p (fun i => u i (x i)) (fun i => v i (z i))) :
    Jet e t x z δ K p 0 m u v := by
  refine ⟨hu,hv,?_⟩
  intro α ha _
  have hα : α = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)
  subst α
  exact h

def fee (t j : κ) : ℕ := if j = t then 1 else 0

theorem count_step (α : List κ) (t j : κ) : (j :: α).count t = α.count t + fee t j := by
  by_cases h : j = t
  · subst j
    simp [fee]
  · rw [List.count_cons_of_ne h,fee,if_neg h,add_zero]

theorem Jet.dir (h : Jet e t x z δ K p (n+1) m u v) (j : κ) (hj : fee t j ≤ m) :
    Jet e t x z δ K (p+1) n (m-fee t j)
      (fun i => directional e j (u i)) (fun i => directional e j (v i)) := by
  refine ⟨fun i => dir_smooth e j (h.left i),fun i => dir_smooth e j (h.right i),?_⟩
  intro α ha hb
  have w := h.bound (j::α) (by simp [ha]) (by rw [count_step]; omega)
  rw [List.length_cons,show p + (α.length+1) = p+1+α.length by omega] at w
  exact w

theorem jet_step (hu : ∀ i, ContDiffAt ℝ ∞ (u i) (x i))
    (hv : ∀ i, ContDiffAt ℝ ∞ (v i) (z i))
    (h : Control δ K p (fun i => u i (x i)) (fun i => v i (z i)))
    (step : ∀ j, fee t j ≤ m → Jet e t x z δ K (p+1) n (m-fee t j)
      (fun i => directional e j (u i)) (fun i => directional e j (v i))) :
    Jet e t x z δ K p (n+1) m u v := by
  refine ⟨hu,hv,?_⟩
  rintro (_|⟨j,α⟩) ha hb
  · exact h
  · rw [count_step] at hb
    rw [List.length_cons] at ha ⊢
    rw [show p + (α.length+1) = p+1+α.length by omega]
    exact (step j (by omega)).bound α (by omega) (by omega)

end
end Cusp.Entry

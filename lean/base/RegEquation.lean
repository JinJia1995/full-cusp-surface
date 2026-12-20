import EntryTransfer
import ValueRate

/-!
# Differentiating the regular physical system

The physical equation holds on a neighborhood of the point in question.
Regularity of the coefficient maps is needed only at the value of the
solution there. Differentiating the local identity first keeps every
coefficient evaluated on its own solution.
-/
namespace Cusp.Reg
open Filter Set Chain
open scoped ContDiff Topology
noncomputable section

variable {κ J D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {x : D} {u : D → E}

theorem commute_dir (e : κ → D) (α : List κ) (j : κ) (hu : ContDiff ℝ ∞ u) :
    directional e j (mixed e α u) = mixed e α (directional e j u) :=
  ValueRate.commute e j α hu

theorem mixed_add_local (e : κ → D) (α : List κ) {f g : D → E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    mixed e α (f + g) x = mixed e α f x + mixed e α g x := by
  induction α generalizing f g with
  | nil => rfl
  | cons i α ih =>
    have h := (Entry.add_dir e i hf hg).symm
    exact (Germ.mixed_eventuallyEq e α h).eq_of_nhds.trans
      (ih (Entry.dir_smooth e i hf) (Entry.dir_smooth e i hg))

theorem mixed_zero (e : κ → D) (α : List κ) :
    mixed e α (0 : D → E) = 0 := by
  have h : ContDiff ℝ ∞ (0 : D → E) := contDiff_const
  simpa only [sub_self] using mixed_sub e α h h

theorem mixed_sum_local (e : κ → D) (α : List κ) (s : Finset J)
    {f : J → D → E} (hf : ∀ j, ContDiffAt ℝ ∞ (f j) x) :
    ContDiffAt ℝ ∞ (∑ j ∈ s, f j) x ∧
      mixed e α (∑ j ∈ s, f j) x = ∑ j ∈ s, mixed e α (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, mixed_zero]
    exact ⟨contDiffAt_const, rfl⟩
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨(hf j).add ih.1, (mixed_add_local e α (hf j) ih.1).trans (congrArg (_ + ·) ih.2)⟩

variable [Fintype J] {e : κ → D} {t : κ} {σ : J → κ} {C : J → E → E →L[ℝ] E}

def Solves (e : κ → D) (t : κ) (σ : J → κ) (C : J → E → E →L[ℝ] E)
    (u : D → E) (x : D) : Prop :=
  ∀ᶠ z in 𝓝 x, directional e t u z + ∑ j, C j (u z) (directional e (σ j) u z) = 0

theorem commuted (α : List κ) (hu : ContDiff ℝ ∞ u)
    (hc : ∀ j, ContDiffAt ℝ ∞ (C j) (u x)) (sol : Solves e t σ C u x) :
    directional e t (mixed e α u) x +
      ∑ j, mixed e α (fun z => C j (u z) (directional e (σ j) u z)) x = 0 := by
  let f := fun j z => C j (u z) (directional e (σ j) u z)
  have hf (j : J) : ContDiffAt ℝ ∞ (f j) x :=
    ((hc j).comp x hu.contDiffAt).clm_apply (Entry.dir_smooth e (σ j) hu.contDiffAt)
  have eq : directional e t u + ∑ j, f j =ᶠ[𝓝 x] (0 : D → E) := by
    filter_upwards [sol] with z hz
    rw [Pi.add_apply, Finset.sum_apply]
    exact hz
  obtain ⟨hs,he⟩ := mixed_sum_local e α Finset.univ hf
  have h := (Germ.mixed_eventuallyEq e α eq).eq_of_nhds
  rw [mixed_zero, mixed_add_local e α (Entry.dir_smooth e t hu.contDiffAt) hs, he] at h
  rw [commute_dir e α t hu]
  exact h

end
end Cusp.Reg

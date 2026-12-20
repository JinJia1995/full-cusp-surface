import NativeRun

/-!
# The maximal physical interval up to a prescribed end time

Take the supremum of all times reached from the same Cauchy data. For
each earlier time choose a solution that extends strictly beyond it.
Uniqueness on overlaps identifies the values from these choices with
one field on every closed prefix. No solution at the supremum is needed.
-/
namespace Cusp.StripNorm
open Set

variable {κ ι E : Type} {D Z : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]

def Reachable (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (A : E → E →L[ℝ] E) (period : ι → D) (domain : Set E)
    (slices : ℝ → Z → D) (t₀ endTime : ℝ) (initial : D → E) (s : ℝ) : Prop :=
  t₀ ≤ s ∧ s ≤ endTime ∧ ∃ U : D → E,
    CauchyStep e t a y b A period domain slices t₀ s (fun z => initial (slices t₀ z)) U

variable {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {A : E → E →L[ℝ] E} {period : ι → D} {domain : Set E} {slices : ℝ → Z → D}
  {t₀ endTime : ℝ} {initial : D → E}

theorem maximal_interval (θ : D →L[ℝ] ℝ)
    (start : ∃ s, t₀ < s ∧ Reachable e t a y b A period domain slices t₀ endTime initial s)
    (unique : ∀ s r : ℝ, t₀ ≤ s → s ≤ endTime → t₀ ≤ r → r ≤ endTime → ∀ U V : D → E,
      CauchyStep e t a y b A period domain slices t₀ s (fun z => initial (slices t₀ z)) U →
      CauchyStep e t a y b A period domain slices t₀ r (fun z => initial (slices t₀ z)) V →
      ∀ x, θ x ∈ Icc t₀ (min s r) → U x = V x) :
    ∃ T : ℝ, t₀ < T ∧ T ≤ endTime ∧
      (∀ s, Reachable e t a y b A period domain slices t₀ endTime initial s → s ≤ T) ∧
      ∃ field : D → E, ∀ s, t₀ ≤ s → s < T → ∃ r, s < r ∧ r ≤ endTime ∧
        ∃ U : D → E, CauchyStep e t a y b A period domain slices t₀ r
          (fun z => initial (slices t₀ z)) U ∧ ∀ x, θ x ∈ Icc t₀ s → field x = U x := by
  classical
  let R := {s | Reachable e t a y b A period domain slices t₀ endTime initial s}
  let T := sSup R
  obtain ⟨s₀,positive,first⟩ := start
  have nonempty : R.Nonempty := ⟨s₀,first⟩
  have bound : ∀ s ∈ R, s ≤ endTime := fun _ hs => hs.2.1
  have maximal : ∀ s ∈ R, s ≤ T := fun _ hs => le_csSup ⟨endTime,bound⟩ hs
  refine ⟨T,positive.trans_le (maximal s₀ first),csSup_le nonempty bound,maximal,?_⟩
  have beyond (s : Ico t₀ T) : ∃ r ∈ R, (s : ℝ) < r :=
    exists_lt_of_lt_csSup nonempty s.property.2
  choose r hr later using beyond
  choose U solution using fun s => (hr s).2.2
  let field : D → E := fun x => if hx : θ x ∈ Ico t₀ T then U ⟨θ x,hx⟩ x else 0
  refine ⟨field,?_⟩
  intro s hs ht
  let v : Ico t₀ T := ⟨s,hs,ht⟩
  refine ⟨r v,later v,(hr v).2.1,U v,solution v,?_⟩
  intro x hx
  have inside : θ x ∈ Ico t₀ T := ⟨hx.1,hx.2.trans_lt ht⟩
  let u : Ico t₀ T := ⟨θ x,inside⟩
  rw [show field x = U u x from dif_pos inside]
  exact unique (r u) (r v) (hr u).1 (hr u).2.1 (hr v).1 (hr v).2.1 _ _
    (solution u) (solution v) x ⟨hx.1,le_min (later u).le (hx.2.trans (later v).le)⟩

end Cusp.StripNorm

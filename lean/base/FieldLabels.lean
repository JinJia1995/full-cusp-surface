import FieldTransfer
import TimePrefix

/-!
# Reading every label on one physical solution

The prefix representative is an extension used to construct the inverse.
At any earlier time both the label and its longitudinal derivative can
be read directly on the original field.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain FromGraph Normal SimpleWave Strip
open scoped Topology ContDiff
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {ψ : D → ℝ}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ v s T Tmax R : ℝ} {n : ℕ} {lo up : Point n}
  {ax : Axes e t a y θ l lo up R} {U : D → E}

variable {c : ℝ} {J : ℝ → Icc lo up → ℝ} {G P : Icc lo up → ℝ}
  {F : Ico t₀ (min T Tmax) → D → E}
  {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
  {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}

def FieldLabels (ax : Axes e t a y θ l lo up R) (U : D → E) (C : Corridor)
    (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax)
    (J : ℝ → Icc lo up → ℝ) : Prop :=
  ∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), ∀ z, let x := ax.point s z
    let p := (g v).φ x
    InnerRoot (branchLabel e a l b U₀ U x) (C.m s) (C.M s) (l x) p ∧
    J s z = (b.ℓ (directional e a U (ax.labelLine s z p)))⁻¹

theorem Realizes.field_labels {C : Corridor}
    (agree : ∀ v : Ico t₀ (min T Tmax), ∀ x, θ x ∈ Icc t₀ (v : ℝ) → F v =ᶠ[𝓝 x] U)
    (align : ∀ v, OnCorridor C (F v) (h v)) (ok : ∀ v, Realizes (h v) (g v))
    (spacing : ∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q ax.point s = J s) :
    FieldLabels ax U C g J := by
  intro v s hs z x p
  have germ (q) : F v =ᶠ[𝓝 (ax.labelLine s z q)] U :=
    agree v _ (by rwa [(ax.labelLine_coord s z q).1])
  have label : branchLabel e a l b U₀ (F v) x = branchLabel e a l b U₀ U x :=
    funext fun q => congrArg (fun y => b.ℓ (y-U₀)) (germ q).eq_of_nhds
  obtain ⟨root,rate⟩ := (align v).root (ok v) s hs z
  refine ⟨?_,?_⟩
  · rw [← label]
    exact root
  · rw [← spacing v s hs,rate]
    exact congrArg (fun y => (b.ℓ y)⁻¹) (Germ.mixed_eventuallyEq e [a] (germ p)).eq_of_nhds

theorem AlongLabels.field
    (along : AlongLabels ax F h g J G P c)
    (agree : ∀ v : Ico t₀ (min T Tmax), ∀ x, θ x ∈ Icc t₀ (v : ℝ) → F v =ᶠ[𝓝 x] U) :
    AlongLabels ax (fun _ => U) h g J G P c := by
  obtain ⟨rate,B,hB,all⟩ := along
  refine ⟨rate,B,hB,?_⟩
  intro z
  let Y := fun v => graphMap e a l (g v).φ (ax.point v z)
  have grad : (fun v => ‖directional e a (F v) (Y v)‖) =
      (fun v => ‖directional e a U (Y v)‖) := by
    funext v
    have time : θ (Y v) = (v : ℝ) := (ax.labelLine_coord v z ((g v).φ (ax.point v z))).1
    have germ := agree v (Y v) (by rw [time]; exact ⟨v.property.1,le_rfl⟩)
    exact congrArg norm (Germ.mixed_eventuallyEq e [a] germ).eq_of_nhds
  obtain ⟨path,product,contact,diverges⟩ := all z
  refine ⟨path,?_,contact,?_⟩
  · intro v
    have eq : ‖directional e a (F v) (Y v)‖ = ‖directional e a U (Y v)‖ := congrFun grad v
    change 1/‖b.ℓ‖ ≤ (G z+((1+1/20)*c)*(T-v))*‖directional e a U (Y v)‖ ∧
      (G z+c*(T-v))*‖directional e a U (Y v)‖ ≤ B
    rw [← eq]
    exact product v
  · change Tendsto (fun v => ‖directional e a U (Y v)‖) atTop atTop ↔ G z = 0
    rw [← grad]
    exact diverges

end
end Cusp.StripNorm

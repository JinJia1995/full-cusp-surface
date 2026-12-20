import FullCuspBudget
import FullCuspMixedStrong
import FullCuspAssembly

/-!
# Uniform cuts for the trigonometric clock family and the reference time

Every target uses the same family of admissible clock parameters.
The value at an inadmissible slope plays no role in the maximization.
-/

namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullCurrent FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}

def pickClock (hδ : 0 < δ) (y : Plane) (p : Slope) : Parameter δ :=
  if hp : ‖p‖ ≤ δ then ⟨δ,p,y,le_rfl,hp⟩ else flat hδ

theorem chosen_rate (hδ : 0 < δ) (y : Plane) (p : Slope) (hp : ‖p‖ ≤ δ) (z : Plane) :
    1 + (pickClock hδ y p).d (y+z) = rate (qCos δ) vSin p z := by
  rw [Parameter.rate]
  simp [pickClock,hp]

/-- A lift of a terminal point relative to the requested center. -/
theorem centered {X : Type*} (g : Plane → X)
    (hg : ∀ j, Function.Periodic g (per j • (Pi.single j 1 : Plane))) (y a : Plane) :
    ∃ z : Plane, (∀ i, |z i| ≤ π) ∧ g (y+z) = g a := by
  let z : Plane := fun i => toIcoMod (per_pos i) (-π) (a i-y i)
  let n := fun i => toIcoDiv (per_pos i) (-π) (a i-y i)
  let V := fun i => n i • (per i • (Pi.single i 1 : Plane))
  have hz : y+z = a - V 0 - V 1 := by
    ext i
    fin_cases i <;> norm_num [V,n,z,Pi.single_apply,toIcoMod] <;> ring
  refine ⟨z,fun i => ?_,?_⟩
  · have hm : z i ∈ Ico (-π) (-π+per i) := toIcoMod_mem_Ico _ _ _
    change -π ≤ z i ∧ z i < -π + 2*π at hm
    exact abs_le.mpr ⟨hm.1,by linarith [hm.2]⟩
  · rw [hz,((hg 1).zsmul (n 1)).sub_eq,((hg 0).zsmul (n 0)).sub_eq]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

theorem clock_height (hδ : 0 < δ) (c : ∀ i : Parameter δ, Cut b J i)
    (y : Plane) (p : Slope) (hp : ‖p‖ ≤ δ) (z : Plane) :
    (c (pickClock hδ y p)).H (y+z) = height (qCos δ) vSin
      (fun p => (c (pickClock hδ y p)).S) p z := by
  unfold Cut.H cap height
  rw [chosen_rate hδ y p hp]

theorem flat_height (hδ : 0 < δ) (c : Cut b J (flat hδ)) (y : Plane) : c.H y = c.S := by
  simp [Cut.H,cap]

theorem Cut.cap_bounds (c : Cut b J i) (hτ : τ < Plane.T w x₀) :
    Plane.T w x₀/2 ≤ c.S ∧ c.S ≤ 2*Plane.T w x₀ := by
  constructor <;> linarith [c.cap_time.1,c.cap_time.2]

def FrameData.width (b : FrameData g N center radius τ) (slow : ℝ) : ℝ :=
  (b.C*g.ref.c + |deriv (w ∘ g.ref.ξ) 0| * b.C) / slow

theorem FrameData.width_nonneg (b : FrameData g N center radius τ)
    {slow : ℝ} (hs : 0 < slow) : 0 ≤ b.width slow := by
  have hp := g.ref.positive
  have hC := b.pos
  unfold width
  positivity

variable [FiniteDimensional ℝ E]

theorem initial_time_error (hδ : 0 < δ) (c : Cut b J (flat hδ))
    (orig : WeakPerturbation N per center radius J) :
    |c.S - Plane.T w x₀| ≤ b.C * size N center radius J := by
  have h := b.flat_bound orig hδ
  unfold FrameData.ξ at h
  linarith only [h,c.err]

/-- Uniform clock and data sizes can always be reduced after choosing
any geometric constant that depends on the plane or on the frame. -/
theorem FrameData.choose (b : FrameData g N center radius τ) (prod : Produces b)
    {α β : ℝ} (ha : 0 < α) (hb : 0 < β) :
    ∃ δ₀ ε₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1/12 ∧ δ₀ ≤ β ∧ 0 < ε₀ ∧
    ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ J : Init E, WeakPerturbation N per center radius J →
    size N center radius J ≤ ε₀ → ∃ c : ∀ i : Parameter δ, Cut b J i,
       ∀ i, b.ξ J i ≤ α ∧ Nonempty (c i).graph.Graph := by
  obtain ⟨δ',ε₀,hδ',hs,hp,solve⟩ := prod α ha
  refine ⟨min δ' β,ε₀,lt_min hδ' hb,(min_le_left _ _).trans hs,min_le_right _ _,hp,?_⟩
  intro δ pos small J data norm
  have h := solve δ pos (small.trans (min_le_left _ _)) J data norm
  let c (i : Parameter δ) := Classical.choice (h i).2
  exact ⟨c,fun i => ⟨(h i).1,(c i).graph.mixed⟩⟩

end
end Cusp.FullClock

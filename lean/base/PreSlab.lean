import ReferenceSlabs

/-!
# Separating the entrance trace from the auxiliary slab

The first reference field can be constructed after fixing the comparison
regions and the two exterior traces. Its entrance trace then completes
the reference data. Dependence on time and longitudinal position alone
gives every transverse period required on the first region.
-/
namespace Cusp.Reg
open Set Frame Normal SimpleWave Strip

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}

theorem longitudinal_period (ax : Axes e t a y θ l lo up R) (low high : Point n)
    (s v : ℝ) (U : D → E) (eq : ∀ x y, θ x = θ y → l x = l y → U x = U y) :
    Cone.Transverse low high (Axes.origin e t) ax.L ax.k s v U U := by
  intro τ _ i hi z w pair
  let shift := liftCell low high (Axes.origin e t) ax.L τ w -
    liftCell low high (Axes.origin e t) ax.L τ z
  have time : θ shift = 0 := by
    simp [shift,liftCell,ax.horizontal]
  have label : l shift = 0 := by
    unfold StripNorm.cellPair at pair
    simp [shift,liftCell,ax.read,pair,Pi.single_eq_of_ne hi.symm]
  have periodic : Function.Periodic U shift := by
    intro x
    exact eq _ _ (by rw [map_add,time,add_zero]) (by rw [map_add,label,add_zero])
  exact ⟨periodic,periodic⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)} {ref : Reference b f w x₀ K}
  {ax : Axes e t a y θ l lo up ref.r}

structure AuxiliarySlab (ref : Reference b f w x₀ K)
    (ax : Axes e t a y θ l lo up ref.r) (A : E → E →L[ℝ] E)
    {pre aux : Region e t (Axes.origin e t) ax.L E k N L}
    (first : MovingRegion pre ax.k) (second : MovingRegion aux ax.k)
    (v₂ : D → E) (τ : ℝ) : Prop where
  preLaw : pre.Compatible a y b A
  auxLaw : aux.Compatible a y b A
  stop : Plane.T w x₀+τ ≤ aux.stop
  entrance : BoxContains ax first (Plane.T w x₀-τ)
    (ref.corridor.m (Plane.T w x₀-τ)) (ref.corridor.M (Plane.T w x₀-τ))
  start : BoxContains ax second (Plane.T w x₀-τ)
    (ref.corridor.m (Plane.T w x₀-τ)) (ref.corridor.M (Plane.T w x₀-τ))
  finish : BoxContains ax second (Plane.T w x₀+τ)
    (ref.corridor.m (Plane.T w x₀+τ)) (ref.corridor.M (Plane.T w x₀+τ))
  left : ∀ s ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ),
    ref.TrackTrace θ l v₂ s (-(3*ref.r/2)) (-(ref.r/4))
  right : ∀ s ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ),
    ref.TrackTrace θ l v₂ s (ref.r/4) (3*ref.r/2)

variable {pre aux : Region e t (Axes.origin e t) ax.L E k N L}
  {first : MovingRegion pre ax.k} {second : MovingRegion aux ax.k}
  {v₂ : D → E} {τ : ℝ}

theorem AuxiliarySlab.complete (slab : AuxiliarySlab ref ax A first second v₂ τ)
    {v₁ : D → E}
    (trace : ref.TrackTrace θ l v₁ (Plane.T w x₀-τ) (-(3*ref.r/2)) (3*ref.r/2)) :
    ReferenceSlabs ref ax A first second v₁ v₂ τ :=
  ⟨slab.preLaw,slab.auxLaw,slab.stop,slab.entrance,slab.start,slab.finish,trace,
    slab.left,slab.right⟩

end Cusp.Reg

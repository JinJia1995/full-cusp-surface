import ReferenceSlabs
import RestartCut
import SideGap
import FootCover

/-!
# Comparison on the three arcs from the entrance trace

The bases of the comparison domains lie in the initial slice, up to
common periods. For a side point of coordinate p at time s we allow
a longitudinal spread of d/2 + ν (s - t₀) at the base. The term d/2
allows the domains to cover a neighborhood even when s = t₀.
-/
namespace Cusp.Reg
open Set Frame Normal SimpleWave Strip

variable {D : Type*} {ι κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n}
  {b : Symbols ι E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)} {ref : Reference b f w x₀ K}
  {ax : Axes e t a y θ l lo up ref.r}

/-- Allow a change of transverse representative in a trace identity. -/
def copies (u v : D → E) (B : Set D) : Set D :=
  {x | ∃ z ∈ B, ∃ h, Function.Periodic u h ∧ Function.Periodic v h ∧ x = z+h}

omit [NormedSpace ℝ D] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem eq_copies {u v : D → E} {B : Set D} (h : EqOn u v B) :
    EqOn u v (copies u v B) := by
  rintro _ ⟨z,hz,q,hu,hv,rfl⟩
  rw [hu z,hv z,h hz]

def sideBase (ax : Axes e t a y θ l lo up ref.r)
    (aux : Region e t (Axes.origin e t) ax.L E k N L) (p h : ℝ) : Set D :=
  {x | (∃ z ∈ Icc aux.lo aux.up, x = Axes.origin e t aux.start + ax.L z) ∧ |l x-p| ≤ h}

structure Footprints (ref : Reference b f w x₀ K) (ax : Axes e t a y θ l lo up ref.r)
    (aux : Region e t (Axes.origin e t) ax.L E k N L) (B : Set D) (u₁ u₂ F : D → E)
    (τ v d ν : ℝ) : Prop where
  entry : ∀ z, ∀ p ∈ Icc (ref.corridor.m (Plane.T w x₀-τ)) (ref.corridor.M (Plane.T w x₀-τ)),
    FootCover κ n F u₁ (ax.labelLine (Plane.T w x₀-τ) z p) (copies F u₁ B)
  bands : ∀ s ∈ Icc (Plane.T w x₀-τ) v, ∀ z, ∀ p ∈
    Icc (ref.corridor.m s) (ref.corridor.left s) ∪ Icc (ref.corridor.right s) (ref.corridor.M s),
    FootCover κ n F u₂ (ax.labelLine s z p)
      (copies F u₁ B ∩ copies u₁ u₂ (sideBase ax aux p (d/2+ν*(s-(Plane.T w x₀-τ)))))

variable {pre aux : Region e t (Axes.origin e t) ax.L E k N L}
  {B : Set D} {u₁ v₁ u₂ v₂ F : D → E} {τ v d ν : ℝ}

theorem Footprints.agreement (feet : Footprints ref ax aux B u₁ u₂ F τ v d ν)
    (trace : EqOn F u₁ B) (hd : 0 < d)
    (sol : Prepared pre aux ax.k (restartCut l (ref.track (Plane.T w x₀) 0) d) (f x₀)
      u₁ v₁ u₂ v₂)
    (gap : ∀ s ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ), ∀ p : ℝ,
      (p ≤ ref.corridor.left s ∨ ref.corridor.right s ≤ p) →
      2*d + ν*(s-(Plane.T w x₀-τ)) ≤ |p-ref.track (Plane.T w x₀) 0|)
    (last : v ≤ Plane.T w x₀+τ) : ArcAgreement ref ax u₁ u₂ F τ v := by
  have initial := eq_copies trace
  have side (s) (hs : s ∈ Icc (Plane.T w x₀-τ) v) (z) (p : ℝ)
      (hp : p ∈ Icc (ref.corridor.m s) (ref.corridor.left s) ∪
        Icc (ref.corridor.right s) (ref.corridor.M s)) :
      Related κ n F u₂ (ax.labelLine s z p) := by
    have far := gap s ⟨hs.1,hs.2.trans last⟩ p
      (hp.elim (fun h => Or.inl h.2) (fun h => Or.inr h.1))
    have outside : EqOn u₁ u₂ (sideBase ax aux p (d/2+ν*(s-(Plane.T w x₀-τ)))) := by
      rintro x ⟨⟨r,hr,hrx⟩,dist⟩
      have clear : d ≤ |l x - ref.track (Plane.T w x₀) 0| := by
        have tri := abs_sub_le p (l x) (ref.track (Plane.T w x₀) 0)
        rw [abs_sub_comm p (l x)] at tri
        linarith only [tri,dist,far,hd]
      rw [hrx] at clear ⊢
      exact (sol.restart.exterior hr (restartCut_one hd clear)).1.symm
    exact (feet.bands s hs z p hp).related
      (fun _ hx => (initial hx.1).trans (eq_copies outside hx.2))
  exact ⟨fun z p hp => (feet.entry z p hp).related initial,
    fun s hs z p hp => side s hs z p (Or.inl hp),
    fun s hs z p hp => side s hs z p (Or.inr hp)⟩

end Cusp.Reg

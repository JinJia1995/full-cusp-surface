import MHDFourCusp.FormationFixed

/-!
# Comparing two data with a common plane reference

For each of the four families we compare all eleven angular levels,
including values. We also compare the maximal times of the horizontal
slabs. The two minimizing angles may differ.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8600
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp FullBoundary
open FullCover (Angles)
open PressureEnergy (Space)
open MHDFourCusp.Cauchy (Height SurfaceData)

variable {p q : Problem 2 State} {u : Development p} {v : Development q}
    {c : FourBounds} {ε t s : ℝ} {τ x : Family → ℝ}
    {T X S Y : SurfaceData} {R G : Height}

theorem Formed.attained (h : Formed u c ε τ x T X R t) :
    ∃ y : Angles, t = T Family.rightFast y ∧
      |t-τ Family.rightFast| ≤ ε^16 ∧ |X Family.rightFast y-x Family.rightFast| ≤ ε^16 := by
  obtain ⟨i,y,e⟩ := h.first.2.1.2
  have hi := h.first.2.2.1 i y e
  subst i
  exact ⟨y,e,by rw [e]; exact (h.expansion _).distance y⟩

theorem Formed.pair (h : Formed u c ε τ x T X R t) (g : Formed v c ε τ x S Y G s) :
    (∀ i, normTen (fun y => T i y-S i y) + normTen (fun y => X i y-Y i y) ≤ 44*ε^16) ∧
    |t-s| ≤ 2*ε^16 ∧
    ∃ y z, t = T Family.rightFast y ∧ s = S Family.rightFast z ∧
      |X Family.rightFast y-Y Family.rightFast z| ≤ 2*ε^16 := by
  obtain ⟨y,hy,ht,hx⟩ := h.attained
  obtain ⟨z,hz,hs,hx'⟩ := g.attained
  have close {a b d : ℝ} (l : |a-d| ≤ ε^16) (r : |b-d| ≤ ε^16) :
      |a-b| ≤ 2*ε^16 := by
    rw [two_mul]
    exact (abs_sub_le a d b).trans (add_le_add l ((abs_sub_comm _ _).trans_le r))
  exact ⟨fun i => (h.expansion i).pair (g.expansion i),close ht hs,y,z,hy,hz,close hx hx'⟩

/-- The horizontal lifespan does not depend on which realization of
the same Cauchy problem was used to compute it. -/
theorem Formed.first_unique {w : Development p} {c' : FourBounds} {ε' : ℝ}
    {τ' x' : Family → ℝ} (h : Formed u c ε τ x T X R t)
    (g : Formed w c' ε' τ' x' S Y G s) : t = s := by
  have h₁ := h.first.2.2.2.1
  have h₂ := g.first.2.2.2.1
  rw [h.domain] at h₁
  rw [g.domain] at h₂
  exact h₁.unique h₂

theorem Realized.pair {r : ℝ} {ξ η : Space → State}
    (h : Realized r ε c τ x ξ) (g : Realized r ε c τ x η) :
    ∃ (u : Development (fixedProblem r ε ξ)) (v : Development (fixedProblem r ε η))
      (T X S Y : SurfaceData) (R G : Height) (t s : ℝ),
      Formed u c ε τ x T X R t ∧ Formed v c ε τ x S Y G s ∧
      (∀ i, normTen (fun y => T i y-S i y) + normTen (fun y => X i y-Y i y) ≤ 44*ε^16) ∧
      |t-s| ≤ 2*ε^16 ∧
      ∃ y z, t = T Family.rightFast y ∧ s = S Family.rightFast z ∧
        |X Family.rightFast y-Y Family.rightFast z| ≤ 2*ε^16 := by
  obtain ⟨u,T,X,R,t,_,hu⟩ := h
  obtain ⟨v,S,Y,G,s,_,hv⟩ := g
  exact ⟨u,v,T,X,S,Y,R,G,t,s,hu,hv,hu.pair hv⟩

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.Formed.attained
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.Formed.pair
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.Formed.first_unique
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.Realized.pair

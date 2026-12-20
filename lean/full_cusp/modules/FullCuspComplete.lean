import FullCuspTouch
import FullCuspMatches
import FullCuspRaw

/-!
# Coverage of the whole transverse torus

Given the physical spacings from the clock construction, the terminal
zero on *each* cut and the estimates for their ordinary derivatives
imply a contact above *every* transverse point. All error constants
are measured before the perturbation is selected.
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullCurrent FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

open FullAtlas FullLeaves Branch

variable {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
  {k : Cuts (Parameter δ) 2 E}

def reserve (G : Geometry k) : Geometry k where
  r := G.r
  k := G.k/2
  K := G.K
  a := G.a
  B := G.B
  rad := G.rad
  inner := G.inner
  convex := half_pos G.convex
  slow := G.slow
  fast := G.fast
  ends := G.ends
  bend i y t ht a ha :=
    ⟨(half_lt_self G.convex).le.trans (G.bend i y t ht a ha).1,(G.bend i y t ht a ha).2⟩
  compress := G.compress

theorem reserve_room (G : Geometry k) (i : Parameter δ) (y : Angles)
    (x : ℝ) (hx : x ∈ Icc (-(reserve G).r) (reserve G).r) :
    2*(reserve G).k ≤ k.P i 3 (k.H i y) y x := by
  change 2*(G.k/2) ≤ _
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (G.bend i y _ ⟨(k.high' i y).le,le_rfl⟩ x hx).1

variable [FiniteDimensional ℝ E]

theorem coverage (hδ : 0 < δ) (M : Matches b c m k.toSeparate)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (tight : τ ≤ g.shapeTol) (small : ∀ i : Parameter δ, b.ξ J i ≤ min τ 1)
    (orig : WeakPerturbation N per center radius J)
    (G : Geometry k)
    {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (budget : Budget τ (Plane.T w x₀) G.k K G.a (b.width G.a)
      (584*(C+K*b.width G.a)) δ (size N center radius J))
    {F : Parameter δ → FullMixed.Coord → ℝ}
    (tests : FullSine.Tests (baseline hδ c m hτ hT narrow orig G M.top M.pos) F K C)
    (period : ∀ i t x j, Function.Periodic (fun a => F i (t,a,x))
      (per j • (Pi.single j 1 : Plane))) :
    k.Covered := by
  let h := baseline hδ c m hτ hT narrow orig G M.top M.pos
  let e := 584*(C+K*h.width)*h.ε
  have hw := h.width_nonneg
  have hD : 0 ≤ 584*(C+K*h.width) := by positivity
  have htime : Plane.T w x₀/2 ≤ h.Tf ∧ h.Tf ≤ 2*Plane.T w x₀ :=
    (c (flat hδ)).cap_bounds hT
  have fit := budget.apply htime.1 htime.2 (hτ.trans hT)
    G.convex hK G.slow h.size hD hw
  apply RawClocks.covered (h := h)
  refine { κ := δ
           μ := G.a
           K := K
           δ := e
           η := cost G.k K h.finish δ e
           radius := hδ
           small := budget.small
           narrow := fit.1
           rate := G.slow
           nonnegative := mul_nonneg hD h.size
           mixed := budget.mixed
           budget := le_rfl
           error := fit.2.2
           cut := pickClock hδ
           move := fun y z => y+z
           origin := add_zero
           s := fun y p => (c (pickClock hδ y p)).S
           clock := ?_
           touch := ?_
           raw := ?_ }
  · rw [M.top]
    exact clock_height hδ c
  · intro y p _
    rw [M.top,M.pos,M.rad]
    exact (c _).terminal (m _) hτ hT narrow tight (small _) y
  · intro y p hp
    apply tests.raw _ y δ _ p _ (period (pickClock hδ y p))
    rw [M.top]
    exact clock_height hδ c y p hp

theorem time_at_contact (hδ : 0 < δ) (M : Matches b c m k.toSeparate)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (orig : WeakPerturbation N per center radius J)
    (G : Geometry k) (all : k.Covered) (y : Plane) :
    |T all y - Plane.T w x₀| ≤ (b.C+b.width G.a)*size N center radius J := by
  let h := baseline hδ c m hτ hT narrow orig G M.top M.pos
  obtain ⟨a,ha,hz⟩ := pick_zero all y
  exact h.time_error (pick all y) y (Ioo_subset_Icc_self ha) hz

end
end Cusp.FullClock

#print axioms Cusp.FullClock.coverage

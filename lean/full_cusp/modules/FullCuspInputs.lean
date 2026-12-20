import FullCuspLifespan
import FullCuspContact
import FullCuspPhysical
import FullCuspBridge
import FullCuspTrace

/-!
# The transverse test from the physical equation

The mixed derivatives are taken with physical time held fixed. At the
flat cut the angular error is linear in the perturbation norm. No such
estimate is imposed on the other clocks.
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

open FullMixed FullAtlas Chain Branch FullSine

variable {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
  {k : Cuts (Parameter δ) 2 E}
  {K : ℝ}

theorem Matches.ambient (M : Matches b c m k.toSeparate) (y : Plane)
    (i : Parameter δ) (t : ℝ) (ht : t ∈ Icc k.b (k.H i y)) :
    t ∈ Icc (baseTime w x₀ τ) ((c i).H y) := by
  rw [M.base,M.top] at ht;exact ht

theorem Matches.inside (M : Matches b c m k.toSeparate) {x : ℝ}
    (hx : x ∈ Ioo (-k.R) k.R) : x ∈ Ioo (-g.ref.r) g.ref.r := by
  rw [M.rad] at hx
  exact Ioo_subset_Ioo (neg_le_neg g.win.small.le) g.win.small.le hx

theorem FrameData.pair_bound (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) :
    ∃ K > (0:ℝ), ∀ {δ : ℝ} {J : Init E} {c : ∀ i : Parameter δ, Cut b J i}
      {m : ∀ i, (c i).graph.Graph} {k : Cuts (Parameter δ) 2 E},
      Matches b c m k.toSeparate → 160*Plane.T w x₀ *δ ≤ τ →
      Jet k (fun i => (c i).Jphys (m i)) 12 K ∧ Jet k (fun i => (c i).Pphys (m i)) 12 K := by
  obtain ⟨L,hL,js⟩ := b.Jphys_bound hτ hT
  obtain ⟨Q,_,ps⟩ := b.Pphys_bound hτ hT
  refine ⟨max L Q,hL.trans_le (le_max_left _ _),?_⟩
  intro δ J c m k M narrow
  constructor
  · intro i y t ht x hx
    obtain ⟨reg,test⟩ := js (c i) (m i) narrow y t (M.ambient y i t ht) x (M.inside hx)
    exact ⟨reg,fun a ha => (test a ha).trans (le_max_left _ _)⟩
  · intro i y t ht x hx
    obtain ⟨reg,test⟩ := ps (c i) (m i) narrow y t (M.ambient y i t ht) x (M.inside hx)
    exact ⟨reg,fun a ha => (test a ha).trans (le_max_right _ _)⟩

theorem Matches.position (M : Matches b c m k.toSeparate)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ) :
    ∀ i y, ∀ t ∈ Icc k.b (k.H i y), ∀ x ∈ Ioo (-k.R) k.R,
      (c i).Pphys (m i) (t,y,x) = k.P i 0 t y x := by
  intro i y t ht x _
  rw [M.pos]
  exact (c i).Pphys_eq (m i) hτ hT narrow y t (M.ambient y i t ht) x

variable [FiniteDimensional ℝ E]

theorem spacing_test (M : Matches b c m k.toSeparate)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀ *δ ≤ τ)
    (hδ : 0 < δ) (orig : WeakPerturbation N per center radius J)
    (G : Geometry k) (hK : 0 < K) (jets : Jet k (fun i => (c i).Jphys (m i)) 12 K) :
    Tests (baseline hδ c m hτ hT narrow orig (reserve G) M.top M.pos)
      (fun i => (c i).Jphys (m i)) K (b.C*g.ref.c) := by
  refine ⟨hK.le,?_,reserve_room G,?_,?_⟩
  · intro i y t ht x _
    rw [M.pos]
    exact (c i).Jphys_eq (m i) hτ hT narrow y t (M.ambient y i t ht) x
  · intro i y t ht x hx
    obtain ⟨reg,test⟩ := jets i y t ht x hx
    exact ⟨reg.of_le (by exact_mod_cast (by decide : (3:ℕ) ≤ 12)),fun a ha => test a (ha.trans (by decide))⟩
  · intro y t ht x hx a ha ang
    let j := flat hδ
    have live : t ∈ Icc (baseTime w x₀ τ) ((c j).H y) := by
      rw [flat_height hδ,← M.base]
      exact ht
    have cmp := (c j).flat_angular (m j) hτ hT narrow y t live x (M.inside hx)
      a (ha.trans (by decide)) ang
    have err := mul_le_mul_of_nonneg_right (b.flat_bound orig hδ) g.ref.positive.le
    exact cmp.trans (show b.ξ J (flat hδ)*(g.ref.c/100) ≤
       b.C*g.ref.c*size N center radius J by linarith only [err])

end
end Cusp.FullClock

#print axioms Cusp.FullClock.spacing_test

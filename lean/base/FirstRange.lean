import TopMatch
import UniformTest

/-!
# A common bound for the first variations of the coefficients

The compact set and the graph derivative bound B determine a single
constant before any derivative word is chosen. The graph enters only
in the final chain rule, where the coefficient derivative acts on one
directional derivative of q.
-/

namespace Cusp.StripNorm
open Frame Chain Column
open scoped ContDiff
noncomputable section

variable {ι E D κ F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set (Q ι E)} {B P : ℝ}

theorem FirstRange.entry (hk : IsCompact K) (B : ℝ) (A : Q ι E → F)
    (ha : ∀ z ∈ K, ContDiffAt ℝ ∞ A z) :
    ∃ C : ℝ, ∀ z ∈ K, ‖A z‖ ≤ C ∧ ‖fderiv ℝ A z‖ * B ≤ C := by
  have hc : ContinuousOn A K := fun z hz => (ha z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun z => ‖fderiv ℝ A z‖ * B) K := by
    have he : ContinuousOn (fderiv ℝ A) K := fun z hz =>
      ((ha z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    exact he.norm.mul continuousOn_const
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn hc
  obtain ⟨R,hR⟩ := hk.bddAbove_image hd
  exact ⟨max L R, fun z hz =>
    ⟨(hL z hz).trans (le_max_left _ _), (hR ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩⟩

theorem FirstRange.array (hk : IsCompact K) (B : ℝ) (A : ι → Q ι E → F)
    (ha : ∀ i z, z ∈ K → ContDiffAt ℝ ∞ (A i) z) :
    ∃ C : ℝ, ∀ i z, z ∈ K → ‖A i z‖ ≤ C ∧ ‖fderiv ℝ (A i) z‖ * B ≤ C := by
  choose C hC using fun i => FirstRange.entry hk B (A i) (ha i)
  obtain ⟨R,hR⟩ := (Set.finite_range C).bddAbove
  refine ⟨R,fun i z hz => ?_⟩
  have hi : C i ≤ R := hR ⟨i,rfl⟩
  exact ⟨(hC i z hz).1.trans hi, (hC i z hz).2.trans hi⟩

structure FirstBasic (c : Coeff ι E) (P : ℝ) : Prop where
  normal : ‖c.M‖ ≤ P
  speed : |c.σ| ≤ P
  slope : ‖c.V‖ ≤ P
  polar : ‖c.R‖ ≤ P
  shift : ∀ i, ‖c.C i‖ ≤ P
  transverse : ∀ i, ‖c.D i‖ ≤ P

variable [DecidableEq ι] {b : Normal.Symbols ι E}

structure FirstBounds (b : Normal.Symbols ι E) (z : Q ι E) (B P : ℝ) : Prop
    extends FirstBasic (b.coeff z) P where
  dM : ‖fderiv ℝ (fun u => (b.coeff u).M) z‖ * B ≤ P
  dC : ∀ i, ‖fderiv ℝ (fun u => (b.coeff u).C i) z‖ * B ≤ P
  dV : ‖fderiv ℝ (fun u => (b.coeff u).V) z‖ * B ≤ P
  dR : ‖fderiv ℝ (fun u => (b.coeff u).R) z‖ * B ≤ P
  dJ : ‖fderiv ℝ (fun u => (b.coeff u).J) z‖ * B ≤ P

structure FirstRange (b : Normal.Symbols ι E) (K : Set (Q ι E)) (B P : ℝ) : Prop where
  one : 1 ≤ P
  regular : ∀ z ∈ K, b.RegularAt z
  bounds : ∀ z ∈ K, FirstBounds b z B P

/-- The lower threshold allows the same P to pay for other fixed
constants in the local test. The transverse set may be empty. -/
theorem firstRange_exists (hk : IsCompact K) (hb : ∀ z ∈ K, b.RegularAt z)
    (B p₀ : ℝ) : ∃ P, p₀ ≤ P ∧ FirstRange b K B P := by
  obtain ⟨m,hm⟩ := FirstRange.entry hk B (fun z => (b.coeff z).M)
    (fun z hz => (hb z hz).smooth.M)
  obtain ⟨s,hs⟩ := FirstRange.entry hk B (fun z => (b.coeff z).σ)
    (fun z hz => (hb z hz).smooth.σ)
  obtain ⟨v,hv⟩ := FirstRange.entry hk B (fun z => (b.coeff z).V)
    (fun z hz => (hb z hz).smooth.V)
  obtain ⟨r,hr⟩ := FirstRange.entry hk B (fun z => (b.coeff z).R)
    (fun z hz => (hb z hz).smooth.R)
  obtain ⟨j,hj⟩ := FirstRange.entry hk B (fun z => (b.coeff z).J)
    (fun z hz => (hb z hz).smooth.J)
  obtain ⟨c,hc⟩ := FirstRange.array hk B (fun i z => (b.coeff z).C i)
    (fun i z hz => (hb z hz).smooth.transverse i)
  obtain ⟨d,hd⟩ := FirstRange.array hk B (fun i z => (b.coeff z).D i)
    (fun i z hz => (hb z hz).smooth.D i)
  let A : Finset ℝ := {1,p₀,m,s,v,r,j,c,d}
  obtain ⟨P,hP⟩ := A.bddAbove
  have hm' : m ≤ P := hP (by simp [A])
  have hv' : v ≤ P := hP (by simp [A])
  have hr' : r ≤ P := hP (by simp [A])
  have hc' : c ≤ P := hP (by simp [A])
  refine ⟨P, hP (by simp [A]), hP (by simp [A]), hb, fun z hz => ?_⟩
  refine ⟨⟨(hm z hz).1.trans hm', ?_, (hv z hz).1.trans hv', (hr z hz).1.trans hr',
    fun i => (hc i z hz).1.trans hc', fun i => (hd i z hz).1.trans (hP (by simp [A]))⟩,
    (hm z hz).2.trans hm', fun i => (hc i z hz).2.trans hc', (hv z hz).2.trans hv',
    (hr z hz).2.trans hr', (hj z hz).2.trans (hP (by simp [A]))⟩
  rw [← Real.norm_eq_abs]
  exact (hs z hz).1.trans (hP (by simp [A]))

variable [NormedAddCommGroup D] [NormedSpace ℝ D]
  {q : D → Q ι E} {e : κ → D} {x : D}

structure GraphFirst (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q : D → Q ι E) (x : D) (P : ℝ) : Prop extends FirstBasic (b.coeff (q x)) P where
  dM : ∀ ν, ‖(lineChange e t a y b q x ν).M‖ ≤ P
  dC : ∀ ν i, ‖(lineChange e t a y b q x ν).C i‖ ≤ P
  dV : ∀ ν, ‖(lineChange e t a y b q x ν).V‖ ≤ P
  dR : ∀ ν, ‖(lineVariation e t a y b q x ν).R‖ ≤ P
  dJ : ∀ ν, |(lineVariation e t a y b q x ν).J| ≤ P

omit [DecidableEq ι] in
theorem FirstRange.along (hq : ContDiff ℝ ∞ q) (hd : ∀ i, ‖directional e i q x‖ ≤ B)
    (i : κ) {A : Q ι E → F} (ha : ContDiffAt ℝ ∞ A (q x)) (hp : ‖fderiv ℝ A (q x)‖ * B ≤ P) :
    ‖directional e i (A ∘ q) x‖ ≤ P := by
  have hq' := (contDiff_infty_iff_fderiv.mp hq).1 x
  rw [directional, fderiv_comp _ (ha.differentiableAt (by simp)) hq',
    ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_left (hd i) (norm_nonneg _)).trans hp)

theorem FirstRange.at_graph (g : FirstRange b K B P) (hq : ContDiff ℝ ∞ q) (hk : q x ∈ K)
    (hd : ∀ i, ‖directional e i q x‖ ≤ B) (t a : κ) (y : ι → κ) :
    GraphFirst e t a y b q x P := by
  have h := g.bounds _ hk
  have hs := (g.regular _ hk).smooth
  refine ⟨h.toFirstBasic, fun ν => ?_, fun ν i => ?_, fun ν => ?_, fun ν => ?_, fun ν => ?_⟩
  · exact FirstRange.along hq hd (direction t a y ν) hs.M h.dM
  · exact FirstRange.along hq hd (direction t a y ν) (hs.transverse i) (h.dC i)
  · exact FirstRange.along hq hd (direction t a y ν) hs.V h.dV
  · exact FirstRange.along hq hd (direction t a y ν) hs.R h.dR
  · rw [← Real.norm_eq_abs]
    exact FirstRange.along hq hd (direction t a y ν) hs.J h.dJ

end
end Cusp.StripNorm

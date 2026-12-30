import MHDFourCusp.GraphPointwiseSix
import MHDFourCusp.OrderWeights

/-!
# H⁶ bounds for the restriction to a time graph

The input energies measure physical spatial derivatives evaluated at
events of the graph. The output energies differentiate the composition
itself. All comparisons take place on a single period of the cylinder
with the same spatial volume element. No bound on the absolute height
of the graph or on its support is used.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology
open Divergence (Field SolvesAt)
open PressureWord (step jet step_smooth jet_smooth terms)
open scoped ContDiff

variable {K : Set State} {B H L : ℝ} {n m a b : ℕ}

open MeasureTheory

variable {R : ℝ → ℝ} {s : ℝ} {U : Field} {α : List (Fin 3)} {N : ℕ}

theorem spaceJet_sub_background (β : Word n) (hn : 1 ≤ n) (U : Field) (b : State) :
    spaceJet β (U - fun _ => b) = spaceJet β U := by
  cases n with
  | zero => omega
  | succ n =>
    have he (i : PressureWord.Index) : step i (U - fun _ => b) = step i U := by
      funext x
      exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (f := U) (x := x) b) _
    rw [spaceJet,spaceJet,List.ofFn_succ,List.map_cons,PressureWord.jet_cons,
      PressureWord.jet_cons,he]

theorem cylinderJet_sub_background (hα : 1 ≤ α.length) (f : Space → State) (b : State) :
    cylinderJet α (f - fun _ => b) = cylinderJet α f := by
  cases α with
  | nil => simp at hα
  | cons i α =>
    have he : Chain.directional spatialAxis i (f - fun _ => b) = Chain.directional spatialAxis i f := by
      funext x
      exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (f := f) (x := x) b) _
    rw [cylinderJet,cylinderJet,Chain.mixed_cons,Chain.mixed_cons,he]

namespace Six

/-- The undifferentiated energy is measured relative to the rest state. -/
structure PhysicalEnergy (R : ℝ → ℝ) (s : ℝ) (U : Field) (L : ℝ) : Prop where
  base : IntegrableOn (square R s (U - fun _ => rest)) cylinder ∧
    normSq R s (U - fun _ => rest) ≤ L
  spatial : ∀ k, 1 ≤ k → k ≤ 6 → ∀ β : Word k,
    IntegrableOn (square R s (spaceJet β U)) cylinder ∧ normSq R s (spaceJet β U) ≤ L

theorem PhysicalEnergy.nonneg (h : PhysicalEnergy R s U L) : 0 ≤ L :=
  (integral_nonneg (fun _ => sq_nonneg _)).trans h.base.2

/-- Extract a single physical jet from the existing total square sum. -/
theorem of_raw_one {W : Field} (hr : ContDiff ℝ ∞ R)
    (hw : ∀ y, ContDiffAt ℝ ∞ W (push R (event s y)))
    (hi : IntegrableOn (squares R s (raw N W)) cylinder)
    (hl : energy R s (raw N W) ≤ L) (hn : n ≤ N) (β : Word n) :
    IntegrableOn (square R s (spaceJet β W)) cylinder ∧ normSq R s (spaceJet β W) ≤ L := by
  have hc : ContinuousOn (square R s (spaceJet β W)) cylinder :=
    ((restrictGraph_spaceJet_smooth hr hw β).continuous.norm.pow 2).continuousOn
  obtain ⟨ht,hu⟩ := squeeze hc (fun _ _ => sq_nonneg _) hi
    (fun z _ => le_squareSum (raw N W) (push R (event s z))
      ⟨⟨n,Nat.lt_succ_of_le hn⟩,β⟩)
  exact ⟨ht,hu.trans hl⟩

theorem PhysicalEnergy.of_raw_smooth (hR : ContDiff ℝ ∞ R)
    (hu : ∀ y, ContDiffAt ℝ ∞ U (push R (event s y))) (hn : 6 ≤ N)
    (hi : IntegrableOn (squares R s (raw N (U - fun _ => rest))) cylinder)
    (hl : energy R s (raw N (U - fun _ => rest)) ≤ L) :
    PhysicalEnergy R s U L := by
  have hw (y) : ContDiffAt ℝ ∞ (U - fun _ => rest) (push R (event s y)) :=
    (hu y).sub contDiffAt_const
  have he := fun {n : ℕ} (h₁ : n ≤ N) => of_raw_one (s := s) (R := R)
    hR hw hi hl h₁
  constructor
  · simpa only [spaceJet_zero] using he (Nat.zero_le N) (fun _ => 0)
  · intro k hk hm β
    simpa only [spaceJet_sub_background β hk] using he (hm.trans hn) β

theorem PhysicalEnergy.of_raw (h : Slice K B H R s U) (hn : 6 ≤ N)
    (hi : IntegrableOn (squares R s (raw N (U - fun _ => rest))) cylinder)
    (hl : energy R s (raw N (U - fun _ => rest)) ≤ L) :
    PhysicalEnergy R s U L :=
  of_raw_smooth h.height.smooth h.smooth hn hi hl

private theorem sum_integral {ι : Type} [Fintype ι] {Y : ι → Field}
    (h : ∀ i, IntegrableOn (square R s (Y i)) cylinder ∧ normSq R s (Y i) ≤ L) :
    IntegrableOn (squares R s Y) cylinder ∧ energy R s Y ≤ Fintype.card ι * L := by
  let f (i : ι) := square R s (Y i)
  have hi (i) (_ : i ∈ (Finset.univ : Finset ι)) :
      Integrable (f i) (volume.restrict cylinder) := (h i).1
  refine ⟨integrable_finset_sum Finset.univ hi,?_⟩
  change (∫ z in cylinder, ∑ i, f i z) ≤ _
  rw [integral_finset_sum Finset.univ hi]
  simpa only [Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => ∫ z in cylinder, f i z) L
      (fun i _ => (h i).2)

theorem PhysicalEnergy.positive (h : PhysicalEnergy R s U L) :
    IntegrableOn (squares R s (positiveSix U)) cylinder ∧
      energy R s (positiveSix U) ≤ Fintype.card PositiveSix * L :=
  sum_integral fun i => h.spatial (i.1.val+1) (by omega) (by omega) i.2

theorem length_square {ι : Type} [Fintype ι] (Y : ι → Field) (x : Point) :
    lengthSum Y x ^ 2 ≤ (Fintype.card ι : ℝ) * squareSum Y x := by
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) (fun i => ‖Y i x‖)

def cost (C : ℝ) := C^2 * Fintype.card PositiveSix * Fintype.card PositiveSix

theorem integrate {C : ℝ} (h : Slice K B H R s U) (e : PhysicalEnergy R s U L)
    (hb : ∀ z ∈ cylinder, ‖cylinderJet α (restrictGraph R s U) z‖ ≤
      C * spatialSix U (push R (event s z))) :
    IntegrableOn (fun z => ‖cylinderJet α (restrictGraph R s U) z‖^2) cylinder ∧
      (∫ z in cylinder, ‖cylinderJet α (restrictGraph R s U) z‖^2) ≤ cost C * L := by
  obtain ⟨hi,hu⟩ := e.positive
  let A := C^2 * (Fintype.card PositiveSix : ℝ)
  have ha : 0 ≤ A := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hp (z) (hz : z ∈ cylinder) :
      ‖cylinderJet α (restrictGraph R s U) z‖^2 ≤ A*squares R s (positiveSix U) z := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2).trans ?_
    rw [mul_pow]
    unfold A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (length_square _ _) (sq_nonneg _)
  have hh := ((h.contDiff α).continuous.norm.pow 2).continuousOn (s := cylinder)
  obtain ⟨hv,hv'⟩ := squeeze hh (fun _ _ => sq_nonneg _) (Integrable.const_mul hi A) hp
  rw [integral_const_mul] at hv'
  exact ⟨hv,hv'.trans ((mul_le_mul_of_nonneg_left hu ha).trans_eq (mul_assoc _ _ _).symm)⟩

end Six
/-- Positive-order estimates differentiate the physical state directly.
The constant does not depend on the particular height, fractional time,
solution, or energy bound. -/
theorem graph_six_positive (hK : IsCompact K) (ho : K ⊆ Ω) (B H : ℝ) :
    ∃ C > (0:ℝ), ∀ {R s U L}, Six.Slice K B H R s U → Six.PhysicalEnergy R s U L →
      ∀ α : List (Fin 3), 1 ≤ α.length → α.length ≤ 6 →
        IntegrableOn (fun z => ‖cylinderJet α (restrictGraph R s U) z‖^2) cylinder ∧
        (∫ z in cylinder, ‖cylinderJet α (restrictGraph R s U) z‖^2) ≤ C*L := by
  obtain ⟨A,_,ha⟩ := graph_six_pointwise hK ho B H
  refine ⟨max 1 (Six.cost A),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro R s U L h e α hα hb
  obtain ⟨hi,hl⟩ := Six.integrate h e (ha h α hα hb)
  exact ⟨hi,hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) e.nonneg)⟩

/-- The conclusion is definitionally the ordered graph-restart Six
predicate on the background-subtracted trace. -/
theorem graph_six_energy (hK : IsCompact K) (ho : K ⊆ Ω) (B H : ℝ) :
    ∃ C > (0:ℝ), ∀ {R s U L}, Six.Slice K B H R s U → Six.PhysicalEnergy R s U L →
      ∀ α : List (Fin 3), α.length ≤ 6 →
        IntegrableOn (fun z => ‖cylinderJet α (restrictGraph R s U - fun _ => rest) z‖^2) cylinder ∧
        (∫ z in cylinder, ‖cylinderJet α (restrictGraph R s U - fun _ => rest) z‖^2) ≤ C*L := by
  obtain ⟨A,_,ha⟩ := graph_six_positive hK ho B H
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro R s U L h e α hb
  by_cases hα : 1 ≤ α.length
  · rw [cylinderJet_sub_background hα]
    obtain ⟨hi,hl⟩ := ha h e α hα hb
    exact ⟨hi,hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) e.nonneg)⟩
  · have he : α = [] := List.length_eq_zero_iff.mp (by omega)
    subst α
    exact ⟨e.base.1,e.base.2.trans (le_mul_of_one_le_left e.nonneg (le_max_left _ _))⟩

/-- A single raw energy of order N ≥ 6 suffices, including applications
where a higher order was needed earlier to control the low derivatives. -/
theorem graph_six_of_raw (hK : IsCompact K) (ho : K ⊆ Ω) (B H : ℝ) :
    ∃ C > (0:ℝ), ∀ {R s U L N}, Six.Slice K B H R s U → 6 ≤ N →
      IntegrableOn (squares R s (raw N (U - fun _ => rest))) cylinder →
      energy R s (raw N (U - fun _ => rest)) ≤ L →
      ∀ α : List (Fin 3), α.length ≤ 6 →
        IntegrableOn (fun z => ‖cylinderJet α (restrictGraph R s U - fun _ => rest) z‖^2) cylinder ∧
        (∫ z in cylinder, ‖cylinderJet α (restrictGraph R s U - fun _ => rest) z‖^2) ≤ C*L := by
  obtain ⟨C,hC,h⟩ := graph_six_energy hK ho B H
  exact ⟨C,hC,fun {_ _ _ _ _} hs hn hi hl => h hs (Six.PhysicalEnergy.of_raw hs hn hi hl)⟩

end MHDFourCusp.MHD.CartesianEnergy
end

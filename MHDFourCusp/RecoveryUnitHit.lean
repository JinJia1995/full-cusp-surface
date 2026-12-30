import MHDFourCusp.RecoveryUnitWeight
import MHDFourCusp.RecoveryUnitProduct

/-! The original singleton needs only a first derivative of the full
operator. On the physical prefix the already-proved composition bound
supplies it; no separate global inverse or derivative test is needed. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box)
open Top (Tube)

variable {q : Chart} {x : Point}
theorem hit_bound_units (P₀ : ℝ) (hop : ∀ i, ‖step i (operator q.e ∘ state q) x‖ ≤ P₀)
    (α : Word) (i : Index) :
    ‖hit q α i x‖^2 ≤ (P₀*1)^2 * normalSq q (α.erase i) x := by
  have hb := hop i
  rw [mul_one]
  unfold hit normalSq
  exact (Equivalence.op_sq (pow_le_pow_left₀ (norm_nonneg _) hb 2) _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (insertion_le _) 2)
      (sq_nonneg _))

theorem hits_bound_units (P₀ : ℝ) (hop : ∀ i, ‖step i (operator q.e ∘ state q) x‖ ≤ P₀) (α : Word) :
    hitSq q α x ≤ (α.length : ℝ) * (P₀ * 1)^2 *
      ∑ i, (α.count i : ℝ) * normalSq q (α.erase i) x := by
  rw [mul_assoc, Finset.mul_sum]
  refine (counted_sq α (fun i => hit q α i x)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _))
  rw [mul_left_comm ((P₀ * 1)^2)]
  exact mul_le_mul_of_nonneg_left (hit_bound_units P₀ hop α i) (Nat.cast_nonneg _)

def HitOn (b : Box) (q : Chart) (P₀ : ℝ) : Prop :=
  b.On fun x => ∀ i, ‖step i (operator q.e ∘ state q) x‖ ≤ P₀

variable {b : Box} {cut : ℝ → ℝ} {u : State}
  {r R D c₀ B M L t P₀ : ℝ} {β α : Word} {N : ℕ}
private theorem joint_sum {I : Type} [Fintype I] {f : I → Point → ℝ}
    (hf : ∀ i, b.Joint (f i)) : b.Joint (fun x => ∑ i, f i x) :=
  continuousOn_finset_sum (f := fun i (p : ℝ × PressureEnergy.Space) => f i (PressureEnergy.event p.1 p.2))
    Finset.univ (fun i _ => hf i)

private theorem mass_sum {I : Type} [Fintype I] {f : I → Point → ℝ}
    (hf : ∀ i, b.Joint (f i)) (ht : t ∈ Icc b.start b.stop) :
    b.mass (fun x => ∑ i, f i x) t = ∑ i, b.mass (f i) t := by
  simp only [PressureEnergy.Box.mass, Finset.mul_sum]
  exact MeasureTheory.integral_finset_sum Finset.univ (fun i _ => (hf i).integrable ht)


variable (h : Tube b q cut u r R D c₀)
include h
theorem hit_mass_units (hop : HitOn b q P₀) (ht : t ∈ Icc b.start b.stop) (α : Word) :
    b.mass (hitSq q α) t ≤ (α.length : ℝ) * (P₀ * 1)^2 *
      ∑ i, (α.count i : ℝ) * b.mass (normalSq q (α.erase i)) t := by
  have hn (i) := (normal_joint h.toStrip (α.erase i)).const_mul (α.count i : ℝ)
  have hb := (hits_joint h.toStrip α).mass_le
    ((joint_sum hn).const_mul ((α.length : ℝ) * (P₀ * 1)^2))
    (fun s ha z hz => hits_bound_units P₀ (hop s ha z hz) α) ht
  rw [b.mass_const_mul, mass_sum hn ht] at hb
  simpa only [b.mass_const_mul] using hb


theorem hit_weighted_units (e : UnitDensity b q B M L)
    (hstate : 0 ≤ stateCost M L) (hgeo : 0 ≤ geoCost M L)
    (hop : HitOn b q P₀) (ht : t ∈ Icc b.start b.stop)
    (ha : α.length = N) :
    adjusted b q N α t * b.mass (hitSq q α) t ≤
      (N:ℝ) * (P₀ * 1)^2 * B^2 * ((N:ℝ) * (cost M L * control b q N t) +
        adjusted b q N α t * shorter b q α t) := by
  let w := adjusted b q N α t
  let A := cost M L * control b q N t
  have he : (∑ i, (α.count i : ℝ) * b.mass (lowerSq q (α.erase i)) t) = shorter b q α t := by
    refine (Finset.sum_subset (Finset.subset_univ α.toFinset) ?_).symm
    intro i _ hi
    simp [List.count_eq_zero_of_not_mem (List.mem_toFinset.not.mp hi)]
  have hh (i : Index) : (α.count i : ℝ) * (w * b.mass (normalSq q (α.erase i)) t) ≤
      B^2 * ((α.count i : ℝ) * A + w * ((α.count i : ℝ) * b.mass (lowerSq q (α.erase i)) t)) := by
    by_cases hi : i ∈ α
    · obtain ⟨hn,hp⟩ := removed hi ha
      refine (mul_le_mul_of_nonneg_left (normal_weighted_local h e hstate hgeo ht hn hp)
        (Nat.cast_nonneg (α.count i))).trans_eq ?_
      unfold w A
      ring
    · simp [List.count_eq_zero_of_not_mem hi]
  have hh' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    count_sum, ha, ← Finset.mul_sum, he] at hh'
  have hm := hit_mass_units h hop ht α
  rw [ha] at hm
  refine (mul_le_mul_of_nonneg_left hm (adjusted_nonneg h ht N α)).trans ?_
  rw [mul_left_comm _ ((N:ℝ) * (P₀ * 1)^2), mul_assoc ((N:ℝ) * (P₀ * 1)^2)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hh'
  exact mul_left_comm _ _ _

theorem fine_weighted_units (e : UnitDensity b q B M L)
    (hstate : 0 ≤ stateCost M L) (hgeo : 0 ≤ geoCost M L)
    (hop : HitOn b q P₀) (sources : SourceOn b q M L) (ht : t ∈ Icc b.start b.stop)
    (hN : 2 ≤ N) (hα : α.length = N) :
    adjusted b q N α t * b.mass (Top.fineSq q α) t ≤
      coefficient N B M L P₀ 1 * control b q N t + fineRest b q N B M L P₀ 1 α t := by
  refine (mul_le_mul_of_nonneg_left (fine_mass_units h sources ht (hN.trans_eq hα.symm))
    (adjusted_nonneg h ht N α)).trans ?_
  rw [mul_left_comm _ (fineFactor M L), mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hit_weighted_units h e hstate hgeo hop ht hα))
    (fineFactor_nonneg _ _)).trans_eq ?_
  unfold coefficient fineRest hitFactor
  ring


end MHDFourCusp.MHD.PressureWord.Recovery
end

namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box)
open Top (Tube)
open Hierarchy (sliceSup)

theorem Uniform.hit_on {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {N : ℕ}
    {R r D c₀ U S P : ℝ} {K : Set Q}
    (a : Uniform q.e K N (max U (max R S)) P)
    (hk : b.On (fun x => state q x ∈ K))
    (h : Tube b q cut u r R D c₀)
    (hn : 1 ≤ N)
    (hu : ∀ t ∈ Icc b.start b.stop, sliceSup b q N U t)
    (hs : ∀ t ∈ Icc b.start b.stop, Slope b q S t) :
    HitOn b q P := by
  intro t ht z hz i
  exact (a.at_slice_units hk h ht (hu t ht) (hs t ht) hz).op.first hn i

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.Uniform.hit_on
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.fine_weighted_units

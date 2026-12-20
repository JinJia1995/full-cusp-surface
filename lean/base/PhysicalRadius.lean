import CubicDistance

/-!
# A physical interval around each contact

Compactness gives one distance from the contact labels to the two
endpoints of the label interval. The cubic lower bound then gives a
fixed interval of physical positions contained in the image of each
regular slice, even as its minimum spacing tends to zero.
-/
namespace Cusp.SimpleWave
open Set

theorem contact_radius {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {G u : Ω → ℝ} {r : ℝ} (cg : Continuous G) (cu : Continuous u)
    (inside : ∀ z, G z = 0 → |u z| < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, G z = 0 → |u z| + δ ≤ r := by
  let K := {z | G z = 0}
  have compact : IsCompact K := (isClosed_eq cg continuous_const).isCompact
  by_cases ex : K.Nonempty
  · obtain ⟨w,hw,high⟩ := compact.exists_isMaxOn ex cu.abs.continuousOn
    refine ⟨r-|u w|,sub_pos.mpr (inside w hw),?_⟩
    intro z hz
    have bound : |u z| ≤ |u w| := high (show z ∈ K from hz)
    exact (add_le_add_right bound _).trans_eq (add_sub_cancel _ _)
  · exact ⟨1,one_pos,fun z hz => (ex ⟨z,hz⟩).elim⟩

theorem physical_radius {r u δ A : ℝ} {f : ℝ → ℝ}
    (hd : 0 < δ) (ha : 0 < A) (inside : |u|+δ ≤ r)
    (diff : ∀ p ∈ Icc (-r) r, ∃ J, HasDerivAt f J p ∧ 0 < J)
    (low : ∀ p ∈ Icc (-r) r, A*|p-u|^3 ≤ |f p-f u|)
    (x : ℝ) (hx : |x-f u| ≤ A*δ^3) :
    ∃ p ∈ Icc (-r) r, f p = x := by
  have cont : ContinuousOn f (Icc (-r) r) :=
    fun p hp => (diff p hp).choose_spec.1.continuousAt.continuousWithinAt
  have strict : StrictMonoOn f (Icc (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont
    intro p hp
    obtain ⟨J,hJ,pos⟩ := diff p (interior_subset hp)
    rwa [hJ.deriv]
  have hu : u ∈ Icc (-r) r := abs_le.mp ((le_add_of_nonneg_right hd.le).trans inside)
  have left := left_mem_Icc.mpr (hu.1.trans hu.2)
  have right := right_mem_Icc.mpr (hu.1.trans hu.2)
  have gap (p : ℝ) (hp : p ∈ Icc (-r) r) (hδ : δ ≤ |p-u|) :
      A*δ^3 ≤ |f p-f u| :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hδ 3) ha.le).trans (low p hp)
  have lo := gap (-r) left (by
    rw [abs_of_nonpos (sub_nonpos.mpr hu.1)]
    linarith only [inside,neg_le_abs u])
  have hi := gap r right (by
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
    linarith only [inside,le_abs_self u])
  rw [abs_of_nonpos (sub_nonpos.mpr (strict.monotoneOn left hu hu.1))] at lo
  rw [abs_of_nonneg (sub_nonneg.mpr (strict.monotoneOn hu right hu.2))] at hi
  apply intermediate_value_Icc (hu.1.trans hu.2) cont
  exact ⟨by linarith only [lo,(abs_le.mp hx).1],by linarith only [hi,(abs_le.mp hx).2]⟩

end Cusp.SimpleWave

import StrongComparison
import SlabExtension

/-!
# The common time interval and the choice of representative

A smooth representative agrees with the physical field on a neighborhood
of every point of the closed slab. The spatial integrals are therefore
unchanged at both endpoints. All statements concern a tail of the sequence.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory Entry SimpleWave StripNorm Chain Weights
open scoped ContDiff Topology

variable {n N : ℕ} {R b : ℝ} {period : Fin n → ℝ}
  {hr : 0 < R} {hp : ∀ i, 0 < period i}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V W : ℕ → Space n → E}

theorem CylinderCauchy.germ (cau : CylinderCauchy hr period hp N V b)
    (same : ∀ᶠ i in atTop, ∀ x, time n x ≤ b → V i =ᶠ[𝓝 x] W i) :
    CylinderCauchy hr period hp N W b := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp same
  intro ε hε
  obtain ⟨m,hm⟩ := cau ε hε
  refine ⟨max k m,?_⟩
  intro i hi j hj t ht
  obtain ⟨ik,im⟩ := max_le_iff.mp hi
  obtain ⟨jk,jm⟩ := max_le_iff.mp hj
  let ax := axes hr period hp
  have eq : (fun z => spatialDensity e none N (V i) (V j) (ax.cylinder t z)) =
      (fun z => spatialDensity e none N (W i) (W j) (ax.cylinder t z)) := by
    funext z
    have live := (ax.cylinder_coord t z).1.trans_le ht.2
    unfold spatialDensity
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [(Germ.mixed_eventuallyEq e α (hk i ik _ live)).eq_of_nhds,
      (Germ.mixed_eventuallyEq e α (hk j jk _ live)).eq_of_nhds]
  have result := hm i im j jm t ht
  change Integrable (fun z => spatialDensity e none N (V i) (V j) (ax.cylinder t z))
      (cylinderVolume hr period hp) ∧
    (∫ z, spatialDensity e none N (V i) (V j) (ax.cylinder t z) ∂cylinderVolume hr period hp) ≤ ε
      at result
  rw [eq] at result
  exact result

theorem CylinderCauchy.lower (cau : CylinderCauchy hr period hp N V b)
    (sm : ∀ i, ContDiff ℝ ∞ (V i)) {p : ℕ} (le : p ≤ N) :
    CylinderCauchy hr period hp p V b := by
  intro ε hε
  obtain ⟨k,hk⟩ := cau ε hε
  refine ⟨k,?_⟩
  intro i hi j hj t ht
  obtain ⟨finite,small⟩ := hk i hi j hj t ht
  let ax := axes hr period hp
  let F := fun p z => spatialDensity e none p (V i) (V j) (ax.cylinder t z)
  have sub (z) : F p z ≤ F N z := by
    unfold F spatialDensity
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro α hα
    obtain ⟨len,space⟩ := Cell.mem_spatialWords.mp hα
    exact Cell.mem_spatialWords.mpr ⟨len.trans (Nat.succ_le_succ le),space⟩
  have cont : Continuous (F p) :=
    (Reg.spatial_cont e none p (sm i) (sm j)).comp
      (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id))
  have int : Integrable (F p) (cylinderVolume hr period hp) :=
    finite.mono' cont.aestronglyMeasurable (ae_of_all _ fun z => by
      have nonneg : 0 ≤ F p z := spatialDensity_nonneg _ _ _ _ _ _
      rw [Real.norm_of_nonneg nonneg]
      exact sub z)
  exact ⟨int,(integral_mono int finite sub).trans small⟩

theorem CylinderCauchy.slice (cau : CylinderCauchy hr period hp (2*sob (n+1)+1) W b)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    SliceCauchy (axes hr period hp) (cylinderVolume hr period hp) W t := by
  intro ε hε
  obtain ⟨k,hk⟩ := cau ε hε
  exact ⟨k,fun i hi j hj => hk i hi j hj t ht⟩

end Cusp.Cartesian

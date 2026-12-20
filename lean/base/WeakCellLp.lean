import CellStrong

/-!
# Restricting a spatial derivative to a closed cell

A weak derivative is given on the ambient space, while the smooth
derivatives in the mass identity are functions on the cell subtype.
The inclusion pushes the cell measure forward to restricted volume.
Consequently the square of the L² error on the subtype is the integral
of the squared pointwise error over the cell.
-/
namespace Cusp.Cartesian
open Set Strip MeasureTheory Filter
open scoped Topology
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem cell_restrict_mem (a b : Point n) (g : Point n → E)
    (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    MemLp (fun z : Icc a b => g z.val) 2 (Cell.cellVolume a b) :=
  hg.comp_measurePreserving (f := Subtype.val)
    ⟨measurable_subtype_coe,map_comap_subtype_coe measurableSet_Icc volume⟩

def cellRow (a b : Point n) (g : Point n → E)
    (hg : MemLp g 2 (volume.restrict (Icc a b))) : Lp E 2 (Cell.cellVolume a b) :=
  (cell_restrict_mem a b g hg).toLp _

theorem cellRow_ae (a b : Point n) (g : Point n → E)
    (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    ⇑(cellRow a b g hg) =ᵐ[Cell.cellVolume a b] fun z => g z.val :=
  (cell_restrict_mem a b g hg).coeFn_toLp

theorem cellRow_norm_sq (a b : Point n) (g : Point n → E)
    (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    ‖cellRow a b g hg‖^2 = ∫ x in Icc a b, ‖g x‖^2 :=
  (Reg.cell_norm_sq (cell_restrict_mem a b g hg)).trans
    (integral_subtype_comap measurableSet_Icc (fun x => ‖g x‖^2))

theorem cellRow_sub_norm_sq (a b : Point n) (u g : Point n → E)
    (hu : MemLp u 2 (volume.restrict (Icc a b)))
    (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    ‖cellRow a b u hu - cellRow a b g hg‖^2 = ∫ x in Icc a b, ‖u x - g x‖^2 := by
  unfold cellRow
  rw [← MemLp.toLp_sub]
  exact cellRow_norm_sq a b (u - g) (hu.sub hg)

theorem cellRow_tendsto (a b : Point n) (g : Point n → E)
    (hg : MemLp g 2 (volume.restrict (Icc a b))) (u : ℕ → Point n → E)
    (hu : ∀ i, MemLp (u i) 2 (volume.restrict (Icc a b)))
    (lim : Tendsto (fun i => ∫ x in Icc a b, ‖u i x - g x‖^2) atTop (𝓝 0)) :
    Tendsto (fun i => cellRow a b (u i) (hu i)) atTop (𝓝 (cellRow a b g hg)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have conv := Real.continuous_sqrt.continuousAt.tendsto.comp lim
  rw [Real.sqrt_zero] at conv
  refine conv.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,← cellRow_sub_norm_sq a b (u i) g (hu i) hg,
    Real.sqrt_sq (norm_nonneg _)]

end
end Cusp.Cartesian

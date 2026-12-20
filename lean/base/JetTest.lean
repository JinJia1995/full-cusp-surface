import CellWeak

/-!
# Testing the difference of two limiting spatial derivatives

The scalar projection of a limiting derivative is only in L². To use
it in the weak identity, first multiply the corresponding smooth
projection by a cutoff that vanishes on the two normal faces. The
cutoff times the projected difference belongs to L², so the pairing
passes to the limit by strong convergence.
-/
namespace Cusp.Reg
open Set Filter Strip MeasureTheory Chain
open scoped Topology ContDiff

variable {D : Type*} {E κ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem jet_test (e : κ → D) (lo up : Point n) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (s : ℝ) (u : ℕ → D → E) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (β : List κ)
    {U V : Lp E 2 (Cell.cellVolume lo up)}
    (conv : Tendsto (fun i => smoothJet e lo up o L s (u i) (hu i) β) atTop (𝓝 U))
    (φ : E →L[ℝ] ℝ) (j : Fin (n+1))
    (zero : ∀ ψ : Point n → ℝ, ContDiff ℝ 1 ψ →
      (∀ z ∈ Icc lo up, z j = lo j ∨ z j = up j → ψ z = 0) →
      (∫ z, ψ z.val * φ (U z - V z) ∂Cell.cellVolume lo up) = 0)
    (χ : Point n → ℝ) (hc : ContDiff ℝ 1 χ)
    (faces : ∀ z ∈ Icc lo up, z j = lo j ∨ z j = up j → χ z = 0) :
    (∫ z, (χ z.val * φ (U z - V z)) * φ (U z) ∂Cell.cellVolume lo up) = 0 := by
  have cut : MemLp (fun z : Icc lo up => χ z.val) ⊤ (Cell.cellVolume lo up) :=
    (hc.continuous.comp continuous_subtype_val).memLp_top_of_hasCompactSupport
      (isClosed_tsupport _).isCompact _
  have diff : MemLp (fun z => φ (U z - V z)) 2 (Cell.cellVolume lo up) :=
    φ.comp_memLp' ((Lp.memLp U).sub (Lp.memLp V))
  have test : MemLp (fun z => χ z.val * φ (U z - V z)) 2 (Cell.cellVolume lo up) :=
    diff.mul' cut
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_l2_pair conv φ test)
    tendsto_const_nhds (Eventually.of_forall ?_)
  intro i
  let X := fun z => o s + L z
  let ψ := fun z => χ z * φ (mixed e β (u i) (X z))
  have hX : ContDiff ℝ 1 X := contDiff_const.add L.contDiff
  have hψ : ContDiff ℝ 1 ψ := hc.mul (φ.contDiff.comp
    (((Composition.smooth e β (hu i)).of_le (by simp)).comp hX))
  have boundary (z) (hz : z ∈ Icc lo up) (side : z j = lo j ∨ z j = up j) :
      ψ z = 0 := by
    simp only [ψ,faces _ hz side,zero_mul]
  refine (integral_congr_ae ?_).trans (zero ψ hψ boundary)
  filter_upwards [smoothJet_ae e lo up o L s (u i) (hu i) β] with z hz
  rw [hz,mul_right_comm]
  rfl

end Cusp.Reg

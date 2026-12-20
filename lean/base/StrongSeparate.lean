import CellInterior
import JetSeparation
import WeakJetPair
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Separation of weak limits on a cell

We record the property of smooth restrictions that survives every
weak limit. A continuous linear functional vanishing on all such
restrictions must vanish on the limit. For two candidate derivatives
we use the projected difference, multiplied by a cutoff, to define
this functional. Evaluating it on both derivatives gives the integral
of a weighted square.
-/
namespace Cusp.Reg
open Set Filter MeasureTheory Strip Chain
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cellLp (lo up : Point n) (g : Point n → E) (hg : ContDiff ℝ 1 g) :
    Lp E 2 (Cell.cellVolume lo up) :=
  MemLp.toLp (fun z : Icc lo up => g z.val)
    ((hg.continuous.comp continuous_subtype_val).memLp_of_hasCompactSupport
      (isClosed_tsupport _).isCompact)

theorem cellLp_ae (lo up : Point n) (g : Point n → E) (hg : ContDiff ℝ 1 g) :
    ⇑(cellLp lo up g hg) =ᵐ[Cell.cellVolume lo up] fun z => g z.val := by
  have mem : MemLp (fun z : Icc lo up => g z.val) 2 (Cell.cellVolume lo up) :=
    (hg.continuous.comp continuous_subtype_val).memLp_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  exact mem.coeFn_toLp

def InSmoothClosure (lo up : Point n) (U : Lp E 2 (Cell.cellVolume lo up)) : Prop :=
  ∀ χ : Lp E 2 (Cell.cellVolume lo up) →L[ℝ] ℝ,
    (∀ g : Point n → E, ∀ hg : ContDiff ℝ 1 g, χ (cellLp lo up g hg) = 0) → χ U = 0

theorem inSmoothClosure_zero (lo up : Point n) :
    InSmoothClosure lo up (0 : Lp E 2 (Cell.cellVolume lo up)) := by
  intro χ _
  exact map_zero χ

theorem inSmoothClosure_jet {D : Type*} {κ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : κ → D) (lo up : Point n) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (s : ℝ) (u : D → E) (hu : ContDiff ℝ ∞ u) (β : List κ) :
    InSmoothClosure lo up (smoothJet e lo up o L s u hu β) := by
  intro χ vanish
  have coord : ContDiff ℝ 1 (fun z => o s + L z) := contDiff_const.add L.contDiff
  exact vanish (fun z => mixed e β u (o s + L z))
    (((Composition.smooth e β hu).of_le (by simp)).comp coord)

variable {lo up : Point n} {U V : Lp E 2 (Cell.cellVolume lo up)}

theorem InSmoothClosure.sub (hU : InSmoothClosure lo up U) (hV : InSmoothClosure lo up V) :
    InSmoothClosure lo up (U - V) := by
  intro χ vanish
  rw [map_sub,hU χ vanish,hV χ vanish,sub_zero]

theorem InSmoothClosure.limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → Lp E 2 (Cell.cellVolume lo up)}
    (closed : ∀ᶠ i in l, InSmoothClosure lo up (u i))
    (lim : ∀ χ : Lp E 2 (Cell.cellVolume lo up) →L[ℝ] ℝ,
      Tendsto (fun i => χ (u i)) l (𝓝 (χ U))) : InSmoothClosure lo up U := by
  intro χ vanish
  exact tendsto_nhds_unique_of_eventuallyEq (lim χ) tendsto_const_nhds
    (closed.mono fun _ hi => hi χ vanish)

set_option maxHeartbeats 2000000 in
theorem InSmoothClosure.separate [FiniteDimensional ℝ E]
    (hU : InSmoothClosure lo up U) (hV : InSmoothClosure lo up V) (j : Fin (n+1))
    (tests : ∀ φ : E →L[ℝ] ℝ, ∀ ψ : Point n → ℝ, ContDiff ℝ 1 ψ →
      (∀ z ∈ Icc lo up, z j = lo j ∨ z j = up j → ψ z = 0) →
      (∫ z, ψ z.val * φ (U z) ∂Cell.cellVolume lo up) =
        ∫ z, ψ z.val * φ (V z) ∂Cell.cellVolume lo up) : U = V := by
  obtain ⟨χ,hχ,faces,pos,bdd⟩ := cell_cutoff lo up j
  have meas : Measurable (fun z : Icc lo up => χ z.val) :=
    (hχ.continuous.comp continuous_subtype_val).measurable
  refine lp_separation (χ := fun z => χ z.val) pos bdd meas ?_
  intro φ
  let μ := Cell.cellVolume lo up
  let f := fun z : Icc lo up => χ z.val * φ (U z - V z)
  have cut : MemLp (fun z : Icc lo up => χ z.val) ⊤ μ :=
    (hχ.continuous.comp continuous_subtype_val).memLp_top_of_hasCompactSupport
      (isClosed_tsupport _).isCompact _
  have diff : MemLp (fun z => φ (U z - V z)) 2 μ :=
    φ.comp_memLp' ((Lp.memLp U).sub (Lp.memLp V))
  have test : MemLp f 2 μ := diff.mul' cut
  let pair := (innerSL ℝ (test.toLp f)).comp (φ.compLpL 2 μ)
  have rep (W : Lp E 2 μ) : pair W = ∫ z, f z * φ (W z) ∂μ := by
    unfold pair
    rw [ContinuousLinearMap.comp_apply,innerSL_apply,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [test.coeFn_toLp,φ.coeFn_compLpL W] with z hz hφ
    rw [hz,hφ,RCLike.inner_apply,starRingEnd_apply,star_trivial,mul_comm]
  have vanish (g : Point n → E) (hg : ContDiff ℝ 1 g) : pair (cellLp lo up g hg) = 0 := by
    let ψ := fun z => χ z * φ (g z)
    have hψ : ContDiff ℝ 1 ψ := hχ.mul (φ.contDiff.comp hg)
    have boundary (z) (hz : z ∈ Icc lo up) (side : z j = lo j ∨ z j = up j) : ψ z = 0 := by
      simp only [ψ,faces z hz side,zero_mul]
    have mem : MemLp (fun z : Icc lo up => ψ z.val) 2 μ :=
      (hψ.continuous.comp continuous_subtype_val).memLp_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    rw [rep]
    refine (integral_congr_ae ?_).trans (zero_pair_difference U V φ mem (tests φ ψ hψ boundary))
    filter_upwards [cellLp_ae lo up g hg] with z hz
    rw [hz]
    exact mul_right_comm _ _ _
  refine zero_pair_difference U V φ test ?_
  rw [← rep,← rep,hU pair vanish,hV pair vanish]

end
end Cusp.Reg

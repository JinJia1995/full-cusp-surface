import TerminalExteriorJet
import SlabUniform
import JoinField

namespace Cusp.Cartesian

open Set Filter SimpleWave Strip Chain StripNorm
open scoped ContDiff Topology

variable {n k N : ℕ} {R L : ℝ} {period : Fin n → ℝ} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω : Set E}

/-- On a bounded longitudinal slab, the comparison fields give a common
first-jet bound for the actual finite-order solution outside the fixed core. -/
theorem exterior_spatial_bound (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (prof : Branch.Profile A f w x₀ Ω)
    {aux : Reg.Region e none (Axes.origin e none) (axes hr period hp).L E k N L}
    {data V : Space n → E} {U F Y : ℕ → Space n → E} {Tᵢ : ℕ → ℝ}
    {t₀ T Tmax p d Dext : ℝ} {H : Set E}
    (sol : ClassicalLimit (axes hr period hp) aux (cylinderVolume hr period hp) data
      (fun i => Reg.full (time n) t₀ (U i) (F i)) T V)
    (hs : 0 ≤ t₀) (hmax : T ≤ Tmax) (lim : Tendsto Tᵢ atTop (𝓝 T))
    (hy : ∀ i, ContDiff ℝ ∞ (Y i))
    (hper : ∀ i j, Function.Periodic (Y i) ((axes hr period hp).period j))
    (hbound : ∀ i v, v ∈ Icc t₀ Tmax →
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal n) H (Y i) v Dext)
    (hfar : ∀ i x, time n x ∈ Ico t₀ (Tᵢ i) → 2*d < |longitudinal n x-p| →
      F i =ᶠ[𝓝 x] Y i)
    (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, time n x ∈ Ioo t₀ T →
      |longitudinal n x| ≤ a → 2*d < |longitudinal n x-p| →
      ∀ j : Fin (n+1), ‖directional e (some j) V x‖ ≤ B := by
  obtain ⟨B,hB,slab⟩ := slab_uniform hr hp prof a ha Dext
  refine ⟨B,hB,?_⟩
  intro x hx hax far j
  have hregular : time n x ∈ Ioo 0 T := ⟨hs.trans_lt hx.1,hx.2⟩
  have hslab : time n x ∈ Icc t₀ Tmax := ⟨hx.1.le,hx.2.le.trans hmax⟩
  apply Cusp.TerminalUpgrade.exterior_jet_bound sol hregular B (Y := Y)
  · filter_upwards [lim.eventually (lt_mem_nhds hx.2)] with i hi
    have hj : Reg.full (time n) t₀ (U i) (F i) =ᶠ[𝓝 x] F i := by
      filter_upwards [((time n).continuous.tendsto x).eventually (lt_mem_nhds hx.1)] with z hz
      exact if_neg (not_le.mpr hz)
    exact hj.trans (hfar i x ⟨hx.1.le,hi⟩ far)
  · intro i
    exact (slab (Y i) (hy i) (hper i) H x hax (hbound i _ hslab)).2 [some j]
      (by simp) (by simp)

end Cusp.Cartesian

#print axioms Cusp.Cartesian.exterior_spatial_bound

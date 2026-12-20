import SmoothLift
import SlabPassage
import PrefixDevelopment
import ClassicalSlab

/-!
# Local bounds for the spatial derivatives up to the initial slice

Choose an intermediate time r between b and the contact time T. For
all sufficiently large indices, the distance to contact on [0,b] is
at least r-b. We pass the resulting uniform bound to the derivatives
of the limit at each positive time, with the same constant down to zero.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory SimpleWave StripNorm Chain Strip
open scoped ContDiff Topology

variable {n k N : ℕ} {R K c P D₀ T : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω H : Set E}
  {pre aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N K}
  {J : List (Index n) → Lp E 2 (Cell.cellVolume pre.lo pre.up)} {U : Space n → E}

theorem development_gradient (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (prof : Branch.Profile A f w x₀ Ω) (hc : 0 < c)
    (dev : ClassicalDevelopment (axes hr period hp) pre aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c P D₀ J T U)
    (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 ≤ b) (hT : b < T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, time n x ∈ Ioc 0 b → |longitudinal n x| ≤ a →
      ∀ i : Fin (n+1), ‖fderiv ℝ U x (e (some i))‖ ≤ L := by
  rcases hb.eq_or_lt with h | _
  · subst b
    exact ⟨0,le_rfl,fun _ hx => (not_le.mpr hx.1 hx.2).elim⟩
  obtain ⟨_,_,_,_,_,Tᵢ,Y,lim,app,sol,_⟩ := dev
  obtain ⟨r,gap,early⟩ := exists_between hT
  have live : ∀ᶠ i in atTop, r < Tᵢ i := lim.eventually (lt_mem_nhds early)
  obtain ⟨V,sm,per,same⟩ := slab_extensions app.per app.past (live.mono fun _ hi => gap.trans hi)
  obtain ⟨M,bound⟩ := app.bound (c*(r-b)) (mul_pos hc (sub_pos.mpr gap))
  obtain ⟨L,hL,estimate⟩ := slab_uniform hr hp prof a ha M
  refine ⟨L,hL,?_⟩
  intro x hx ha' j
  have ht : time n x ∈ Ioo 0 T := ⟨hx.1,hx.2.trans_lt hT⟩
  have conv := sol.jets x ht (fun _ => x) tendsto_const_nhds (e (some j))
  apply le_of_tendsto conv.norm
  filter_upwards [live,same] with i hi eq
  have here : time n x ∈ Ico 0 (Tᵢ i) := ⟨hx.1.le,hx.2.trans_lt (gap.trans hi)⟩
  have dist : r-b ≤ Tᵢ i-time n x := sub_le_sub hi.le hx.2
  have slice := (bound i _ here (mul_le_mul_of_nonneg_left dist hc.le)).germ
    (W := V i) (fun z hz => eq z (hz.trans_le hx.2))
  have point := (estimate (V i) (sm i) (per i) H x ha' slice).2 [some j] (by simp) (by simp)
  change ‖fderiv ℝ (Y i) x (e (some j))‖ ≤ L
  rw [← (eq x hx.2).fderiv_eq (𝕜 := ℝ)]
  exact point

variable {D : Fin n → E → E →L[ℝ] E}

theorem development_slab (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (prof : Branch.Profile A f w x₀ Ω) (hc : 0 < c)
    (dev : ClassicalDevelopment (axes hr period hp) pre aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c P D₀ J T U)
    (per : ∀ i, Function.Periodic U (period i • e (some i.succ)))
    (states : ∀ x, time n x ∈ Ico 0 T → U x ∈ H)
    (cont : ∀ x, time n x ∈ Ico 0 T → ContinuousWithinAt U {y | 0 ≤ time n y} x)
    (pde : ∀ x, time n x ∈ Ioo 0 T → ContDiffAt ℝ 1 U x ∧ equation A D U x)
    (b : ℝ) (hb : 0 ≤ b) (lt : b < T) :
    ClassicalSlab period A D H 0 b U := by
  refine ⟨per,fun x hx => states x ⟨hx.1,hx.2.trans_lt lt⟩,?_,
    fun x hx => pde x ⟨hx.1,hx.2.trans_lt lt⟩,?_⟩
  · intro x hx
    exact (cont x ⟨hx.1,hx.2.trans_lt lt⟩).mono (fun _ hy => hy.1)
  · intro a ha
    obtain ⟨L,hL,grad⟩ := development_gradient hr hp prof hc dev a ha b hb lt
    refine ⟨L,hL,?_⟩
    intro t ht z hz j
    apply grad _ _ _ j
    · simpa [time,Axes.origin,e] using ht
    · have h : |z 0| ≤ a := abs_le.mpr ⟨hz.1 0,hz.2 0⟩
      simpa [longitudinal,Axes.origin,e] using h

omit [CompleteSpace E] in
/-- Right continuity in spacetime makes the initial traces continuous
as functions of space. Hence volume-almost-everywhere agreement is
sufficient for the pointwise comparison on the initial slice. -/
theorem slab_trace_eq {H' : Set E} {b : ℝ} {V : Space n → E}
    (u : ClassicalSlab period A D H 0 b U) (v : ClassicalSlab period A D H' 0 b V)
    (hb : 0 ≤ b) (ae : ∀ᵐ z ∂volume, U (spatial n z) = V (spatial n z)) :
    ∀ x, time n x = 0 → U x = V x := by
  have inside (z : Point n) : time n (spatial n z) ∈ Icc 0 b := ⟨le_rfl,hb⟩
  have hu : Continuous (U ∘ spatial n) :=
    u.cont.comp_continuous (spatial n).continuous inside
  have hv : Continuous (V ∘ spatial n) :=
    v.cont.comp_continuous (spatial n).continuous inside
  have same : U ∘ spatial n = V ∘ spatial n := (hu.ae_eq_iff_eq (μ := volume) hv).mp ae
  intro x hx
  have lift : spatial n (spaceProj n x) = x := by
    funext i
    cases i with
    | none => exact hx.symm
    | some j => rfl
  simpa only [Function.comp_apply,lift] using congrFun same (spaceProj n x)

end Cusp.Cartesian

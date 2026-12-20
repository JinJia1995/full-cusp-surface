import PrefixTrace
import ClosedDerivative

/-!
# The right derivative on the initial slice

The derivative of a representative on the whole space may depend on
its values at negative times. We instead pass to a single field of
derivatives on the half-open lifespan and verify differentiability
relative to that set. The comparison estimates hold on closed convex
subsets meeting time zero, so the equation passes to the right trace
as well as to the interior.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory SimpleWave StripNorm Chain Strip
open scoped ContDiff Topology

section
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def RightRegular (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (T : ℝ) (U : Space n → E) : Prop :=
  let Q := {x | time n x ∈ Ico 0 T}
  ∃ J : Space n → Space n →L[ℝ] E, ContinuousOn J Q ∧
    ∀ x ∈ Q, HasFDerivWithinAt U (J x) Q x ∧
      J x (e none) + A (U x) (J x (e (some 0))) +
        (∑ j, D j (U x) (J x (e (some j.succ)))) = 0

theorem right_box_convex (n : ℕ) (b a : ℝ) :
    Convex ℝ {x | time n x ∈ Icc 0 b ∧ |longitudinal n x| ≤ a} := by
  have h : {x | time n x ∈ Icc 0 b ∧ |longitudinal n x| ≤ a} =
      (time n ⁻¹' Icc 0 b) ∩ (longitudinal n ⁻¹' Icc (-a) a) := by
    ext x
    exact and_congr_right fun _ => abs_le
  rw [h]
  exact ((convex_Icc 0 b).linear_preimage (time n).toLinearMap).inter
    ((convex_Icc (-a) a).linear_preimage (longitudinal n).toLinearMap)

theorem right_box_mem {x : Space n} {T b a : ℝ}
    (ht : time n x < b) (ha : |longitudinal n x| < a) :
    {z | time n z ∈ Icc 0 b ∧ |longitudinal n z| ≤ a} ∈ 𝓝[{z | time n z ∈ Ico 0 T}] x := by
  have near : {z | time n z ≤ b ∧ |longitudinal n z| ≤ a} ∈ 𝓝 x :=
    inter_mem (((time n).continuous.tendsto x).eventually (ge_mem_nhds ht))
      (((longitudinal n).continuous.abs.tendsto x).eventually (ge_mem_nhds ha))
  exact mem_of_superset (inter_mem_nhdsWithin _ near) fun _ hy =>
    ⟨⟨hy.1.1,hy.2.1⟩,hy.2.2⟩

end

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E} {B : E → LocalEnergy.Form E}
  {Ω : Set E} {U : Space n → E}

theorem right_equation (sys : Branch.Symmetric A D B Ω)
    {x : Space n} {W : ℕ → Space n → E} {J : Space n →L[ℝ] E}
    (safe : U x ∈ Ω) (values : Tendsto (fun i => W i x) atTop (𝓝 (U x)))
    (jets : Tendsto (fun i => fderiv ℝ (W i) x) atTop (𝓝 J))
    (sol : ∀ᶠ i in atTop, equation A D (W i) x) :
    J (e none) + A (U x) (J (e (some 0))) +
      (∑ j, D j (U x) (J (e (some j.succ)))) = 0 := by
  have col (j : Index n) :
      Tendsto (fun i => fderiv ℝ (W i) x (e j)) atTop (𝓝 (J (e j))) :=
    ((ContinuousLinearMap.apply ℝ E (e j)).continuous.tendsto J).comp jets
  have eval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have term (L : E → E →L[ℝ] E) (hL : ContinuousAt L (U x)) (j : Index n) :
      Tendsto (fun i => L (W i x) (fderiv ℝ (W i) x (e j))) atTop (𝓝 (L (U x) (J (e j)))) :=
    (eval.tendsto _).comp ((hL.tendsto.comp values).prodMk_nhds (col j))
  have normal := term A (sys.longitudinal _ safe).continuousAt (some 0)
  have flux := tendsto_finset_sum Finset.univ fun j _ =>
    term (D j) (sys.transverse j _ safe).continuousAt (some j.succ)
  exact tendsto_nhds_unique_of_eventuallyEq (((col none).add normal).add flux)
    tendsto_const_nhds sol

variable [FiniteDimensional ℝ E]
  {k N : ℕ} {R K c P D₀ T : ℝ} {period : Fin n → ℝ}
  {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {H : Set E} {p : Normal.Symbols (Fin n) E}
  {pre aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N K}
  {J : List (Index n) → Lp E 2 (Cell.cellVolume pre.lo pre.up)}

set_option maxHeartbeats 2500000 in
theorem development_right (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (sys : Branch.Symmetric A p.D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    (compact : IsCompact H) (safe : H ⊆ Ω) (hc : 0 < c)
    (law : aux.Compatible (some 0) (fun j : Fin n => some j.succ) p A)
    (states : ∀ x, time n x ∈ Ico 0 T → U x ∈ H)
    (dev : ClassicalDevelopment (axes hr period hp) pre aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c P D₀ J T U) :
    RightRegular A p.D T U := by
  obtain ⟨_,_,_,_,_,Tᵢ,W,lim,app,sol,_⟩ := dev
  let Q := {x | time n x ∈ Ico 0 T}
  let J' := limitField (fun i => fderiv ℝ (W i))
  have atPoint (x) (hx : x ∈ Q) : ContinuousWithinAt J' Q x ∧
      HasFDerivWithinAt U (J' x) Q x ∧
      Tendsto (fun i => fderiv ℝ (W i) x) atTop (𝓝 (J' x)) := by
    obtain ⟨b,hb,early⟩ := exists_between hx.2
    obtain ⟨r,gap,hrT⟩ := exists_between early
    have live : ∀ᶠ i in atTop, r < Tᵢ i := lim.eventually (lt_mem_nhds hrT)
    let a := |longitudinal n x|+1
    let S := {z | time n z ∈ Icc 0 b ∧ |longitudinal n z| ≤ a}
    have near : S ∈ 𝓝[Q] x := right_box_mem hb (lt_add_one _)
    have here : x ∈ S := mem_of_mem_nhdsWithin hx near
    have smooth : ∀ᶠ i in atTop, ∀ z ∈ S, ContDiffAt ℝ ∞ (W i) z := by
      filter_upwards [live] with i hi
      exact fun z hz => app.past i z (hz.1.2.trans_lt (gap.trans hi))
    have cauchy := (prefix_comparison sys prof law compact safe app hc sol.initial
      (hx.1.trans hb.le) gap live a (by unfold a; positivity)).2
    have jets : TendstoUniformlyOn (fun i => fderiv ℝ (W i)) J' atTop S :=
      cauchy.tendstoUniformlyOn_of_tendsto (fun _ hz => (cauchy.cauchySeq hz).tendsto_limUnder)
    obtain ⟨cont,deriv⟩ := closed_derivative (right_box_convex n b a) smooth
      (fun z hz => sol.values z ⟨hz.1.1,hz.1.2.trans_lt early⟩) jets
    exact ⟨(cont x here).mono_of_mem_nhdsWithin near,
      (deriv x here).mono_of_mem_nhdsWithin near,jets.tendsto_at here⟩
  refine ⟨J',fun x hx => (atPoint x hx).1,?_⟩
  intro x hx
  obtain ⟨_,deriv,jets⟩ := atPoint x hx
  refine ⟨deriv,right_equation sys (safe (states x hx)) (sol.values x hx) jets ?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds hx.2)] with i hi
  exact (law.equation (app.phys i x ⟨hx.1,hi⟩).2).self_of_nhds

end Cusp.Cartesian

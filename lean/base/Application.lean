import Assemble
import Embedding
import Columns

/-!
# Consequences of composition on a family of graph slices

The same family of uncomposed graph derivatives supplies three estimates.
The first controls every mixed word through order N. The second isolates
the derivative of order N and estimates the difference left over. The
last one uses the two value equations to exchange a time direction.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

variable {T Ω ι E F G : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t y : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C : ℝ} {f : F → G} {α : List ι}

theorem Data.from_embedding (hd : 2 ≤ d) (hk : IsCompact K) (hv : Convex ℝ K)
    (hq : ∀ s z, q s (X s z) ∈ K) (hr : ∀ s z, r s (X s z) ∈ K)
    (bg : ∀ α : List ι, α.length ≤ N → ∀ s z, ‖mixed e α (r s) (X s z)‖ ≤ C)
    (h : Embedding.Difference m P d N t e X q r C) : Data m P d N e t X q r K C := by
  have hb := h.bounds
  obtain ⟨hq', hr', _, _, _, _, hE, _⟩ := h
  exact ⟨hd,hk,hv,hE.chart,hq',hr',hq,hr,bg,hb⟩

omit [NormedSpace ℝ G] in
/-- The adjusted norm is exactly a power of μ on the right of
the unweighted estimate. -/
theorem measured {v : T → Ω → G} {a : ℝ} {n p : ℕ}
    (hv : Control m (Selection.flat P) (Selection.adjusted P d n p a) v)
    (hc : ∀ s, Continuous (v s)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, Slice.weight P d n p s * Exchange.size m 1 (v s) ≤
      L * P.μ s ^ a * P.F s := by
  obtain ⟨L,hL,h⟩ := hv.estimate (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le) hc
  refine ⟨L,hL,?_⟩
  intro s
  have hi : Selection.adjusted P d n p a s * Exchange.size m 1 (v s) ≤ L * P.F s := h s
  rw [Selection.adjusted,div_mul_eq_mul_div,div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _)] at hi
  rwa [mul_right_comm L]

/-- The complete highest derivative of the difference, with only
Df(q) applied to the highest derivative of q-r subtracted. -/
def residue (e : ι → E) (α : List ι) (f : F → G) (X : T → Ω → E) (q r : T → E → F)
    (s : T) (z : Ω) :=
  mixed e α ((f ∘ q s) - (f ∘ r s)) (X s z) -
    fderiv ℝ f (q s (X s z)) (mixed e α (q s - r s) (X s z))

theorem Data.residue_control (h : Data m P d N e t X q r K C) (hf : ContDiff ℝ ∞ f)
    (ha : 0 < α.length) (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ)) :
    Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (1/10))
      (residue e α f X q r) := by
  have base : Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (1/10))
      (magnitude e X q r []) := by
    have b := Selection.lower_order (p := α.count t) h.bounds {[]} (Finset.singleton_nonempty _)
      h.dim htop (by simp) (by simp) (by
        intro i hi
        rw [Finset.mem_singleton.mp hi]
        exact ha.trans_eq hn)
    simpa only [Finset.prod_singleton] using b
  have df := (contDiff_infty_iff_fderiv.mp hf).2
  obtain ⟨D,hD,_,lip⟩ := Contraction.uniform h.comp h.convex (f := fderiv ℝ f)
    (contDiff_infty.mp df 1)
  have ref : Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (1/10))
      (fun s z => (fderiv ℝ f (q s (X s z)) - fderiv ℝ f (r s (X s z)))
        (mixed e α (r s) (X s z))) := by
    refine base.scale (mul_nonneg hD (h.bounds.nonneg [])) ?_
    intro s z
    rw [magnitude,norm_norm,mul_right_comm D]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (lip _ (h.here s z) _ (h.there s z))
        (h.background α hn.le s z) (norm_nonneg _) (mul_nonneg hD (norm_nonneg _)))
  have rest := h.rest_control hf ha hn htop
  refine (ref.add rest (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le)).of_eq ?_
  intro s z
  rw [residue,leading_difference e α ha (h.state s) (h.ref s) hf]
  abel

theorem Data.residue_estimate (h : Data m P d N e t X q r K C) (hf : ContDiff ℝ ∞ f)
    (ha : 0 < α.length) (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, Slice.weight P d N (α.count t) s *
      Exchange.size m 1 (residue e α f X q r s) ≤ L * P.μ s ^ (1/10 : ℝ) * P.F s := by
  refine measured (h.residue_control hf ha hn htop) ?_
  intro s
  have df := (contDiff_infty_iff_fderiv.mp hf).2
  exact ((smooth e α ((hf.comp (h.state s)).sub (hf.comp (h.ref s)))).sub
    ((df.comp (h.state s)).clm_apply (smooth e α ((h.state s).sub (h.ref s))))).continuous.comp
      (h.cont s)

/-- Only function identities for the two right sides are needed.
No composition estimate at the exchanged index is assumed. -/
theorem Data.columns (h : Data m P d N e t X q r K C)
    {g b : T → Exchange.Graph E} {U Φ : F → ℝ} {L : ℝ}
    (hg : ∀ s, Exchange.Values e t (g s)) (hb : ∀ s, Exchange.Values e t (b s))
    (ht : t ∈ α) (hy : y ≠ t) (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ))
    (hJ : ∀ s, (g s).J ∘ X s = P.J s) (hv : ∀ s, Continuous ((g s).V ∘ X s))
    (hL : 0 ≤ L) (hV : ∀ s z, ‖(g s).V (X s z)‖ ≤ L)
    (hU : ContDiff ℝ ∞ U) (hΦ : ContDiff ℝ ∞ Φ)
    (su : ∀ s, (g s).state = U ∘ q s) (ru : ∀ s, (b s).state = U ∘ r s)
    (sp : ∀ s, (g s).speed = Φ ∘ q s) (rp : ∀ s, (b s).speed = Φ ∘ r s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m (P.J s) (Exchange.w e y α (g s) (b s) ∘ X s) ≤
          B * P.μ s ^ (3/10 : ℝ) * P.F s ∧
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m (P.J s) (Exchange.k e y α (g s) (b s) ∘ X s) ≤
          B * P.μ s ^ (3/10 : ℝ) * P.F s ∧
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m (P.J s) (Exchange.Y e y α (g s) (b s) ∘ X s) ≤
          B * P.μ s ^ (3/10 : ℝ) * P.F s := by
  have hs := ((Exchange.shift_counts ht hy).1.trans hn).le
  refine Columns.gain hg hb ht hy h.dim (by rwa [hn]) h.cont hJ hv hL hV ?_ ?_
  · exact (h.control hU hs).of_eq fun s z => by rw [su,ru]
  · exact (h.control hΦ hs).of_eq fun s z => by rw [sp,rp]


/-- A pure coefficient difference in the reference forcing has no extra
state derivative. Removing the density costs only one half power. -/
theorem Data.coefficient_cost (h : Data m P d N e t X q r K C)
    (hf : ContDiff ℝ ∞ f) {n p : ℕ} (hn : n ≤ N) (hl : α.length ≤ n)
    (ht : α.count t ≤ p) {a : ℝ} (ha : a ≤ -(1/2)) :
    Control m (Selection.flat P) (Selection.adjusted P d n p a)
      (fun s z => mixed e α ((f ∘ q s) - (f ∘ r s)) (X s z)) := by
  have hb := h.control hf (hl.trans hn)
  obtain ⟨L,hL,hd⟩ := hb
  refine ⟨L,hL,?_⟩
  intro s
  obtain ⟨u,hu,hu',hw⟩ := hd s
  refine ⟨u,hu,hu',?_⟩
  have hsize := (Product.remove_density (P.pos s) (Filter.Eventually.of_forall (P.lo s))
    hu.aemeasurable (int_sq m (P.cont s) hu)).2
  change Selection.adjusted P d n p a s * Exchange.size m 1 u ≤ L * P.F s
  rw [Selection.adjusted,div_mul_eq_mul_div,div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _),
    mul_comm (L * P.F s)]
  refine (mul_le_mul_of_nonneg_left hsize (Slice.positive P d n p s).le).trans ?_
  refine Product.transfer (P.pos s) (P.small s) (Real.sqrt_nonneg _) hw ?_
  linarith only [ha, b_mono (s₀ d) (Nat.cast_le.mpr hl) (Nat.cast_le.mpr ht)]

end
end Cusp.Composition

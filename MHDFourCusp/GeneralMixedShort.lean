import MHDFourCusp.GeneralWindow
import MHDFourCusp.MixedEntry

/-!
# Mixed estimates before separation for general profiles

The pure label bounds on the entry slice are obtained from the
physical spatial derivatives at time zero and Mixed.along with
exponent one. The input ray need not extend to a horizontal slab.
-/

set_option autoImplicit false
set_option maxHeartbeats 430000
noncomputable section
namespace MHDFourCusp.MHD.General
open PlaneEquations (Point)
open Set Filter Topology
open PlaneFlow (Below)
open PlaneRays (Background X α event Profile)
open Mixed (initial_eq wave_label LabelEntry Bounds shortCost along)
open Wall (spatial mhd)
open scoped ContDiff

variable {U : Profile} {K : Set State} {T : ℝ → ℝ} {b τ ε C M R : ℝ}
variable {φ : ℝ → State} {N : ℕ} {z : Point}

theorem Window.at_zero (h : Window T K U b φ R N τ M C ε) (ht : ∀ x, 0 < T x) (i : Family) (a : ℝ) :
    LabelEntry N (max 1 (2*M)) ε (PlaneEquations.amplitude i U (X U i)) (Interaction.spacing (X U i)) 0 a := by
  have below (x) : Below T (0,x) := ⟨le_rfl,ht x⟩
  have h₀ (x) := h.bg.initial i (ht x)
  have hx (x) : ContDiffAt ℝ ∞ (X U i) (0,x) := by
    have ht := ((h.bg.velocity i).travel (below x)).smooth
    change ContDiffAt ℝ ∞ (X U i) (0,α U i (0,x)) at ht
    rwa [(h₀ x).2.1] at ht
  have hj (x) : Commuted.Smooth (Interaction.spacing (X U i)) (0,x) :=
    Commuted.D_smooth (0,1) (hx x)
  have hw (x) := Wall.smooth_w mhd i (Entry.regular h.bg (below x))
  have hv (x) : Commuted.Smooth (PlaneEquations.amplitude i U (X U i)) (0,x) := by
    have hb : ContDiffAt ℝ ∞ (Wall.w mhd i U) (Interaction.graph (X U i) (0,x)) := by
      rw [Interaction.graph,(h₀ x).1]
      exact hw x
    exact (hj x).mul (hb.comp _ (contDiffAt_fst.prodMk (hx x)))
  constructor
  · intro k hk
    have he (x) : PlaneEquations.amplitude i U (X U i) (0,x) = Wall.w mhd i U (0,x) := by
      rw [PlaneEquations.amplitude,(h₀ x).2.2,one_mul,Interaction.graph,(h₀ x).1]
      rfl
    rw [initial_eq hv hw he,wave_label]
    exact (h.all (below a) h.time.le i k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h.pos.le)
  · intro k _
    rw [initial_eq hj (g := fun _ => 1) (fun _ => contDiffAt_const) (fun x => (h₀ x).2.2)]
    cases k with
    | zero => simp
    | succ k =>
      have hz (k : ℕ) : Mixed.label k (fun _ => 0) = fun _ => 0 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Mixed.label_succ',ih]; funext; simp [Commuted.L,Commuted.D]
      have hd : Commuted.L (fun _ => 1) = fun _ => 0 := by
        funext; simp [Commuted.L,Commuted.D]
      rw [Mixed.label_succ,hd,hz,abs_zero]
      exact zero_le_one.trans (le_max_left _ _)

theorem Window.short_prior (h : Window T K U b φ R N τ M C ε)
    (hz : Below T z) (ht : z.1 ≤ τ) (i : Family) :
    WeakEstimate.RawStrip i U (X U i) (Bootstrap.q (α U) i z) N 1 (shortCost M C τ) ε := by
  let J := Bootstrap.J (X U) (α U) i z
  have hC := h.costs.pos
  have hM := h.bound
  have hτ := h.time
  have hJ : |J| ≤ 1+4*C*M*τ := by
    have he := (h.spacing hz ht i).trans (mul_le_of_le_one_right (by positivity) h.small)
    have he' := abs_sub_le J 1 0
    rw [sub_zero,sub_zero,abs_one] at he'
    exact he'.trans ((add_le_add he le_rfl).trans_eq (add_comm _ _))
  have hb : |Wall.w mhd i U z| ≤ 2*M*ε := h.all hz ht i 0 (Nat.zero_le _)
  have hg : Interaction.graph (X U i) (Bootstrap.q (α U) i z) = z := h.bg.event_end i hz
  refine ⟨hJ.trans (le_max_left _ _),?_,?_⟩
  · rw [PlaneEquations.amplitude,hg,abs_mul]
    exact (mul_le_mul hJ hb (abs_nonneg _) (by positivity)).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h.pos.le)
  · intro j hj k hk
    have hb' := h.costs.weak _ _ (Entry.regular h.bg hz) (h.bg.states _ hz) _ h.rpos h.unit
      (h.all hz ht) i _ h.rpos (fun l _ d hd => h.all hz ht l d hd) j hj k hk
    rw [Wall.chart_identity (Entry.chart h.bg hz i),hg,pow_one]
    exact hb'.2.trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h.pos.le)

theorem short_mixed {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, R < |x| → φ p x = 0) (N : ℕ)
    (hk : IsCompact K) (ho : K ⊆ oblique) (ht : 0 < τ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U, Background T U (b p) K →
      (∀ x, 0 < T x) → (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → z.1 ≤ τ → ∀ i,
        Bounds i U (X U i) (Bootstrap.q (α U) i z) N 1 D ε := by
  obtain ⟨M,C,hm,hc',hw⟩ := windows hb hc h hf hs N hk ho ht
  obtain ⟨D,hd,h'⟩ := along N hk ho (B := shortCost M C τ) (I := max 1 (2*M))
    (by unfold shortCost; positivity) (by positivity) ht.le
  refine ⟨D,hd,?_⟩
  filter_upwards [hw] with ε hi p T U bg hT h₀ z hz hτ i
  have win := hi p T U bg hT h₀
  have hl : z.1-0 ≤ τ/ε := by
    rw [sub_zero,le_div_iff₀ win.pos]
    exact (mul_le_of_le_one_right hz.1 win.small).trans hτ
  exact h' i T (b p) U K z 1 ε 0 bg hz le_rfl hz.1 hl le_rfl win.pos win.small
    (fun y hy => bg.states _ (bg.event_below i hz hy))
    (fun y hy => win.short_prior (bg.event_below i hz hy) (hy.2.trans hτ) i)
    (win.at_zero hT i _)

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.short_mixed

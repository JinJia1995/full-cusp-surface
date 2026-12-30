import MHDFourCusp.SpacingCost
import MHDFourCusp.LogKernel

/-!
# The regular coefficient in physical space

Inside a strip we differentiate the pulled-back state and divide by
the spacing only once. Outside the strips we sum the four small waves.
All constants precede the choice of the amplitude and the graph.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.RegularCost
open MHD MHD.PlaneEquations PlaneRays PlaneFlow Regional Set Filter Topology
open scoped ContDiff

variable {D r ε B h : ℝ} {K : Set State} {U : PlaneRays.Profile}
  {T : ℝ → ℝ} {A C τ a x : Family → ℝ} {i : Family} {z : PlaneFlow.Point}

def size (U : PlaneRays.Profile) (z : PlaneFlow.Point) := ‖fderiv ℝ U z (0,1)‖

def scale (B : ℝ) := Real.sqrt (Fintype.card Slot) * B

theorem scale_pos (hp : 0 < B) : 0 < scale B :=
  mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)) hp

theorem label_size {n p : ℕ} (hb : 0 < B) (he : 0 < ε)
    (bg : Background T U 1 K) (hz : Below T z)
    (hm : Mixed.Bounds i U (X U i) (Bootstrap.q (α U) i z) n p B ε) :
    Bootstrap.J (X U) (α U) i z * size U z ≤ scale B * ε := by
  let q := Bootstrap.q (α U) i z
  have hx : X U i (z.1,α U i z) = z.2 := (bg.velocity i).at_end hz
  have hg : Interaction.graph (X U i) q = z := Prod.ext rfl hx
  have hu : DifferentiableAt ℝ U (Interaction.graph (X U i) q) := hg.symm ▸ (bg.physical _ hz).diff
  have hh : DifferentiableAt ℝ (X U i) q := (bg.characteristic i hz).diff
  have hp : DifferentiableAt ℝ (pulled U (X U i)) q :=
    hu.comp _ (Interaction.graph_hasFDerivAt hh).differentiableAt
  have hu' : ‖fderiv ℝ (pulled U (X U i)) q (0,1)‖ ≤ Real.sqrt (Fintype.card Slot) * (B*ε) := by
    refine Physical.vector_bound (mul_pos hb he).le ?_
    intro j
    have h₁ := hm (.stateLabel j) 0 0 (Nat.zero_le n)
    change |fderiv ℝ (coord j ∘ pulled U (X U i)) q (0,1)| ≤ B*ε at h₁
    rw [fderiv_comp q (coord j).differentiableAt hp,(coord j).fderiv] at h₁
    rw [Real.norm_eq_abs]
    exact h₁
  rw [pulled,(Interaction.graph_derivatives hh hu).2,hg,norm_smul,Real.norm_eq_abs,
    ← mul_assoc] at hu'
  exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) hu'

theorem exterior_cost (hc : IsCompact K) (ho : K ⊆ oblique) :
    ∃ M ≥ (0:ℝ), ∀ (U : PlaneRays.Profile) z, SolutionAt 1 U z → U z ∈ K →
      ∀ b : ℝ, 0 ≤ b → (∀ i, |wave U i z| ≤ b) → size U z ≤ M*b := by
  choose m hm using fun i => hc.exists_bound_of_continuousOn
    (show ContinuousOn (column i) K from fun _ hu =>
      (column_smooth i (ho hu)).continuousAt.continuousWithinAt)
  refine ⟨∑ i, |m i|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro U z hz hu b h₀ hw
  rw [size,hz.decomposition,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul ((hm i _ hu).trans (le_abs_self _)) (hw i) (abs_nonneg _) (abs_nonneg _)

theorem strip_gap (g : Ready ε 1 D r C T U τ a x)
    (hw : ∀ i, Weighted ε (A i) i T U (τ i))
    (hh : ε^50/2 ≤ h) (hz : Below (lowered T h) z)
    (ht : 73 ≤ z.1) (hi : |α U i z| ≤ 18) :
    ε*(|τ i-z.1|+ε^50) ≤ 5*A i*Bootstrap.J (X U) (α U) i z := by
  have he := g.formation.endpoints.separation.positive
  have hp := (half_pos (pow_pos he 50)).trans_le hh
  have ht' := time_reserve g hp.le hz hi
  have h₀ : Below T z := ⟨hz.1,lt_of_lt_of_le hz.2 (sub_le_self _ hp.le)⟩
  rw [abs_of_pos (show 0 < τ i-z.1 by linarith only [hp,ht'])]
  have hl := mul_le_mul_of_nonneg_left
    (show τ i-z.1+ε^50 ≤ 5*(τ i-z.1) by linarith only [ht',hh]) he.le
  linarith only [hw i z h₀ ht hi,hl]


theorem late_bound {M : ℝ} (g : Ready ε 1 D r C T U τ a x)
    (e : Estimates T U K 6 3 73 18 horizon ε B) (hb : 0 < B)
    (hw : ∀ i, Weighted ε (A i) i T U (τ i))
    (hh : ε^50/2 ≤ h) (hz : Below (lowered T h) z)
    (ht : 73 ≤ z.1) (hi : |α U i z| ≤ 18) (ha : 0 < A i)
    (hm : 5*A i*scale B ≤ M) :
    size U z ≤ majorant ε M τ z.1 := by
  have hp := (half_pos (pow_pos e.pos 50)).trans_le hh
  have h₀ : Below T z := ⟨hz.1,lt_of_lt_of_le hz.2 (sub_le_self _ hp.le)⟩
  have hs := scale_pos hb
  have hm' : 0 ≤ M := le_trans (by positivity) hm
  have he := (e.late z h₀ ht)
  have hl := label_size hb e.pos e.bg h₀ (he.strip i hi)
  have hg := strip_gap g hw hh hz ht hi
  have ht' := mul_le_mul_of_nonneg_right hg (norm_nonneg (fderiv ℝ U z (0,1)))
  change _ * size U z ≤ _ * size U z at ht'
  refine le_trans ?_ (majorant_single e.pos hm' τ z.1 i)
  rw [kernel,← div_eq_mul_inv,le_div_iff₀ (add_pos_of_nonneg_of_pos
    (abs_nonneg _) (pow_pos e.pos _))]
  apply le_of_mul_le_mul_left _ e.pos
  linarith only [ht',mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 5*A i),
    mul_le_mul_of_nonneg_right hm e.pos.le]

theorem gradient (hr : 0 < r) :
    ∃ M > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {h}, ε^50/2 ≤ h → ∀ z, Below (lowered T h) z → size U z ≤ majorant ε M τ z.1 := by
  obtain ⟨A,ha,hw⟩ := weighted hr
  obtain ⟨K,B,hc⟩ := controlled
  obtain ⟨_,c⟩ := hc.exists
  obtain ⟨E,he,he'⟩ := exterior_cost c.compact c.oblique
  have hs := scale_pos c.cost
  let F := ∑ i, 5*A i*scale B
  let M := max (2*scale B) (max (E*B) F)
  have h₁ : 2*scale B ≤ M := le_max_left _ _
  have h₂ : E*B ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₃ : F ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hm : 0 < M := lt_of_lt_of_le (by positivity) h₁
  have hsmall : ∀ᶠ ε in 𝓝 (0:ℝ), B * ε < 1/2 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simp)
  refine ⟨M,hm,?_⟩
  filter_upwards [hw,hc,eventually_nhdsWithin_of_eventually_nhds hsmall]
    with ε w c small D C T U τ a x g h hh z hz
  have e := c.estimate _ _ g.formation.regular (fun y => (g.tops.horizon_bound y).le)
  have hp := (half_pos (pow_pos e.pos 50)).trans_le hh
  have h₀ : Below T z := ⟨hz.1,lt_of_lt_of_le hz.2 (sub_le_self _ hp.le)⟩
  have hbase := majorant_base e.pos hm.le τ z.1
  rcases le_total z.1 73 with ht | ht
  · have hi := (abs_le.mp (e.early_spacing _ h₀ ht .rightFast)).1
    have hl := label_size c.cost e.pos e.bg h₀ (e.early_chart z h₀ ht .rightFast)
    have hj : 1/2 ≤ Bootstrap.J (X U) (α U) .rightFast z := by linarith only [hi,small]
    have hn : 0 ≤ size U z := norm_nonneg _
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hj hn,hl,
      mul_le_mul_of_nonneg_right h₁ e.pos.le]) hbase
  by_cases hex : Bootstrap.Exterior (α U) 18 z
  · have hpow : ε^3 ≤ ε := pow_le_of_le_one e.pos.le e.small (by decide)
    have bound := he' U z (e.bg.physical _ h₀) (e.bg.states _ h₀) (B*ε)
      (mul_pos c.cost c.pos).le (fun j => ((e.late z h₀ ht).exterior hex j 0 (by decide)).trans
        (mul_le_mul_of_nonneg_left hpow c.cost.le))
    exact bound.trans (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right h₂ e.pos.le).trans hbase)
  unfold Bootstrap.Exterior at hex
  push_neg at hex
  obtain ⟨i,hi⟩ := hex
  apply late_bound g e c.cost (w g) hh hz ht hi.le (ha i)
  exact le_trans (Finset.single_le_sum (f := fun i => 5*A i*scale B)
    (fun j _ => (mul_pos (mul_pos (by norm_num) (ha j)) hs).le) (Finset.mem_univ i)) h₃

end MHDFourCusp.RegularCost
end

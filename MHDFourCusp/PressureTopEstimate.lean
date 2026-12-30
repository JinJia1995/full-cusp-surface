import MHDFourCusp.PressureSquares

/-!
# The top-order inequality with explicit source squares

The right-hand side contains shifted value derivatives, the fine
and rough commutator squares, and the collar. In particular neither
the factor proportional to the time count nor an unweighted state
term has been left in the source. The singularity μ^(-4/5) is
integrable against the physical clock.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology
open PressureRows (Chart Eigen)
open PressureEnergy (Box)
open StripNorm (topWords mem_topWords)

/-- The upper bound for p |∂ₜJ| at the fixed order N. -/
def multiplier (N : ℕ) (c₀ : ℝ) := (N:ℝ) * ((1+1/20)*c₀)

/-- The contribution of each word after applying the weight. -/
def dataCost (b : Box) (q : Chart) (N : ℕ) (c₀ H R : ℝ) (α : Word) (t : ℝ) :=
  weight b q N α t * (amount b q α t + |b.collar (current q α) t|) +
    multiplier N c₀ * gainCost H R * b.mass (shiftedSq b q N α t) t

def squareCost (b : Box) (q : Chart) (N : ℕ) (c₀ H R : ℝ) (t : ℝ) :=
  ∑ α ∈ topWords Index N, dataCost b q N c₀ H R α t

def forcingCost (b : Box) (q : Chart) (N : ℕ) (c₀ H R : ℝ) (t : ℝ) :=
  μ b q t ^ (-(4:ℝ)/5) * squareCost b q N c₀ H R t

def initialCost (b : Box) (q : Chart) (N : ℕ) (c₀ H R : ℝ) :=
  total b q N b.start + ∫ t in b.start..b.stop, forcingCost b q N c₀ H R t

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ H C t : ℝ}
  {N : ℕ} {α : Word}

theorem square_pos {x : Point} (h : Smooth q x) (z : State) (w : Fin 2 → State) :
    0 ≤ Coupling.square (A q x) z w :=
  add_nonneg (ConeSpeed.metric_nonneg h.valid.ambient _)
    (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg h.valid.ambient _)

namespace Tube
variable (h : Tube b q cut u r R D c₀)
include h

theorem multiplier_nonneg (N : ℕ) : 0 ≤ multiplier N c₀ :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) h.rate.le)

theorem amount_cont (α : Word) : ContinuousOn (amount b q α) (Icc b.start b.stop) :=
  ((h.clock.cont.rpow_const fun t ht => Or.inl (h.clock.pos t ht).ne').mul
    (h.fine_joint α).mass_cont).add
    ((h.clock.cont.rpow_const fun t ht => Or.inl (h.clock.pos t ht).ne').mul
      (h.rough_joint α).mass_cont)

theorem amount_nonneg (ht : t ∈ Icc b.start b.stop) (α : Word) : 0 ≤ amount b q α t := by
  have hi := h.clock.pos t ht
  have hf : 0 ≤ b.mass (fineSq q α) t := PressureEnergy.Box.mass_nonneg
    (fun s hs z hz => square_pos (h.smooth _ hs _ hz) _ _) ht
  have hr : 0 ≤ b.mass (roughSq q α) t := PressureEnergy.Box.mass_nonneg
    (fun s hs z hz => mul_nonneg (h.smooth s hs z hz).valid.positive.le
      (square_pos (h.smooth s hs z hz) _ _)) ht
  exact add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hi _).le hf)
    (mul_nonneg (Real.rpow_pos_of_pos hi _).le hr)

theorem shifted_cont (N : ℕ) (α : Word) :
    ContinuousOn (fun t => b.mass (shiftedSq b q N α t) t) (Icc b.start b.stop) := by
  refine ContinuousOn.congr (continuousOn_finset_sum (f := fun i t =>
    weight b q N (shift α i) t * b.mass (valueSq q (shift α i)) t) Finset.univ
      (fun i _ => (h.weight_cont N _).mul (h.value_joint _).mass_cont)) ?_
  exact fun _ ht => h.mass_shifted N α ht

theorem shifted_nonneg (N : ℕ) (α : Word) (ht : t ∈ Icc b.start b.stop) :
    0 ≤ b.mass (shiftedSq b q N α t) t := by
  rw [h.mass_shifted N α ht]
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (h.weight_nonneg ht N _) (h.value_nonneg ht _)

theorem data_cont (N : ℕ) (H : ℝ) (α : Word) :
    ContinuousOn (dataCost b q N c₀ H R α) (Icc b.start b.stop) :=
  ((h.weight_cont N α).mul ((h.amount_cont α).add (h.top_current α).collar_cont.abs)).add
    (continuousOn_const.mul (h.shifted_cont N α))

theorem data_nonneg (N : ℕ) (hH : 0 ≤ H) (α : Word) (ht : t ∈ Icc b.start b.stop) :
    0 ≤ dataCost b q N c₀ H R α t :=
  add_nonneg (mul_nonneg (h.weight_nonneg ht N α)
    (add_nonneg (h.amount_nonneg ht α) (abs_nonneg _)))
    (mul_nonneg (mul_nonneg (h.multiplier_nonneg N) (gainCost_nonneg hH R))
      (h.shifted_nonneg N α ht))

theorem forcing_cont (N : ℕ) (H : ℝ) :
    ContinuousOn (forcingCost b q N c₀ H R) (Icc b.start b.stop) :=
  (h.clock.cont.rpow_const fun t ht => Or.inl (h.clock.pos t ht).ne').mul
    (continuousOn_finset_sum (f := dataCost b q N c₀ H R) _ fun α _ => h.data_cont N H α)

theorem forcing_nonneg (N : ℕ) (hH : 0 ≤ H) (ht : t ∈ Icc b.start b.stop) :
    0 ≤ forcingCost b q N c₀ H R t :=
  mul_nonneg (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le
    (Finset.sum_nonneg fun α _ => h.data_nonneg N hH α ht)

theorem single_cost (g : Envelope q.e u r H) (hH : 0 < H)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Icc b.start b.stop) (hα : α.length = N) :
    weight b q N α t * load b q t α ≤ μ b q t ^ (-(4:ℝ)/5) *
      ((2 + multiplier N c₀) * (weight b q N α t * energy b q α t) +
        dataCost b q N c₀ H R α t) := by
  have hw := h.weight_nonneg ht N α
  have hm := h.mixed_loss g hH hN ht hα
  have hr : 1 ≤ μ b q t ^ (-(4:ℝ)/5) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge (h.clock.pos t ht)
      (h.mu_le_one ht) (show -(4:ℝ)/5 ≤ 0 by norm_num)
  have hb := (le_abs_self (b.collar (current q α) t)).trans
    (le_mul_of_one_le_left (abs_nonneg _) hr)
  apply (mul_le_mul_of_nonneg_left (add_le_add (h.work_slice ht α) hb) hw).trans
  rw [mul_add,mul_add]
  refine (add_le_add (add_le_add hm le_rfl) le_rfl).trans_eq ?_
  unfold dataCost multiplier
  ring

theorem sum_cost (g : Envelope q.e u r H) (hH : 0 < H)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Icc b.start b.stop) :
    costs b q N t ≤ (2 + multiplier N c₀) * μ b q t ^ (-(4:ℝ)/5) * total b q N t +
      forcingCost b q N c₀ H R t := by
  have hs := Finset.sum_le_sum (s := topWords Index N)
    fun α ha => h.single_cost g hH hN ht (mem_topWords.mp ha)
  apply hs.trans_eq
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold forcingCost total squareCost
  ring

theorem differential (g : Controlled q.e u r R D C) (hc : 0 ≤ C)
    (ge : Envelope q.e u r H) (hH : 0 < H) (hN : Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Ico b.start b.stop) :
    ∃ v, HasDerivWithinAt (total b q N) v (Ici t) t ∧
      v + damping b q N c₀ t ≤ (2 + multiplier N c₀) * μ b q t ^ (-(4:ℝ)/5) *
        total b q N t + forcingCost b q N c₀ H R t := by
  obtain ⟨v,hv,he⟩ := h.absorption g hc hN ht
  exact ⟨v,hv,he.trans (h.sum_cost ge hH hA (Ico_subset_Icc_self ht))⟩

end Tube


private theorem product_estimate {E W f A a B p : ℝ}
    (he : 0 ≤ E) (hw : 0 ≤ W) (hf : 0 ≤ f) (ha : 1 ≤ a) (hb : a ≤ B)
    (hp : p ≤ -A) {v : ℝ} (hd : v + W ≤ A * E + f) :
    p * a * E + a * v ≤ B * f - W := by
  have hh := zero_le_one.trans ha
  have h₁ := mul_le_mul_of_nonneg_left hd hh
  have h₂ := mul_le_mul_of_nonneg_right hp (mul_nonneg hh he)
  have h₃ := mul_le_mul_of_nonneg_right hb hf
  have h₄ := le_mul_of_one_le_left hw ha
  linarith only [h₁,h₂,h₃,h₄]

/-- The integrating factor has a finite upper bound even on strips
whose minimum spacing is arbitrarily close to zero. -/
private theorem forced_gronwall {μ E W f : ℝ → ℝ} {a b K c : ℝ}
    (w : Time.Clock μ a b c) (hk : 0 ≤ K) (hm : ∀ t ∈ Icc a b, μ t ≤ 1)
    (ce : ContinuousOn E (Icc a b)) (cw : ContinuousOn W (Icc a b))
    (cf : ContinuousOn f (Icc a b))
    (he : ∀ t ∈ Icc a b, 0 ≤ E t) (hw : ∀ t ∈ Icc a b, 0 ≤ W t)
    (hf : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hd : ∀ t ∈ Ico a b, ∃ v, HasDerivWithinAt E v (Ici t) t ∧
      v + W t ≤ K * μ t ^ (-(4:ℝ)/5) * E t + f t) :
    E b + (∫ t in a..b, W t) ≤ Real.exp (5*K/c) * (E a + ∫ t in a..b, f t) := by
  let P := fun t => Time.potential ((4:ℝ)/5) K c (μ t)
  let B := Real.exp (5*K/c)
  have hc := w.rate
  have hs : (4:ℝ)/5 < 1 := by norm_num
  have hB (t) (ht : t ∈ Icc a b) : 1 ≤ Real.exp (P t) ∧ Real.exp (P t) ≤ B := by
    have h₁ : K / (c * (1 - (4:ℝ)/5)) = 5*K/c := by field_simp; ring
    have hn : 0 ≤ 5*K/c := by positivity
    unfold P Time.potential B
    rw [h₁]
    exact ⟨Real.one_le_exp (mul_nonneg hn (Real.rpow_nonneg (w.pos t ht).le _)),
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hn
        (Real.rpow_le_one (w.pos t ht).le (hm t ht) (sub_nonneg.mpr hs.le)))⟩
  have cp : ContinuousOn P (Icc a b) := w.continuousPotential hs K
  have hle : Real.exp (P b) * E b ≤ Real.exp (P a) * E a +
      ∫ t in a..b, B * f t - W t := by
    apply integrate_right w.ordered (cp.rexp.mul ce)
      ((continuousOn_const.mul cf).sub cw)
    intro t ht
    have hi := Ico_subset_Icc_self ht
    obtain ⟨v,hv,hv'⟩ := hd t ht
    obtain ⟨p,hp,hp'⟩ := w.potentialRate hs hk t ht
    rw [← neg_div] at hp'
    refine ⟨_,hp.exp.mul hv,?_⟩
    have hy := product_estimate (he t hi) (hw t hi) (hf t hi)
      (hB t hi).1 (hB t hi).2 hp' hv'
    change Real.exp (P t) * p * E t + Real.exp (P t) * v ≤ _
    rw [mul_comm (Real.exp (P t)) p]
    exact hy
  have ci : ContinuousOn (fun t => B * f t) (uIcc a b) := by
    rw [uIcc_of_le w.ordered]
    exact continuousOn_const.mul cf
  have wi : ContinuousOn W (uIcc a b) := by rwa [uIcc_of_le w.ordered]
  rw [intervalIntegral.integral_sub ci.intervalIntegrable wi.intervalIntegrable,
    intervalIntegral.integral_const_mul] at hle
  have hi := left_mem_Icc.mpr w.ordered
  have ht := right_mem_Icc.mpr w.ordered
  have hb := le_mul_of_one_le_left (he b ht) (hB b ht).1
  have ha := mul_le_mul_of_nonneg_right (hB a hi).2 (he a hi)
  change _ ≤ B * _
  linarith only [ha,hb,hle]

namespace Tube
variable (h : Tube b q cut u r R D c₀)
include h

theorem squares (g : Controlled q.e u r R D C) (hc : 0 ≤ C)
    (ge : Envelope q.e u r H) (hH : 0 < H) (hN : Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) :
    budget b q N c₀ ≤
      Real.exp (5*(2+multiplier N c₀)/c₀) * initialCost b q N c₀ H R :=
  forced_gronwall h.clock (add_nonneg (by norm_num) (h.multiplier_nonneg N))
    (fun _ ht => h.mu_le_one ht) (h.total_cont N) (h.damping_cont N) (h.forcing_cont N H)
    (fun _ ht => h.total_nonneg ht N) (fun _ ht => h.damping_nonneg N ht)
    (fun _ ht => h.forcing_nonneg N hH.le ht) (fun _ ht => h.differential g hc ge hH hN hA ht)

end Tube

/-- The top state energy estimate for the four physical branches.
The right side is a finite sum of the initial energy and explicitly
weighted source squares and boundary terms. No estimates for
commutators or for energy derivatives enter the assumptions. -/
theorem pressure_squares (i : Family) (hu : u ∈ oblique) {d : ℝ} (hd : d ≠ 0) :
    ∃ e : Eigen, e.Magnetosonic i u d ∧ ∃ r > (0:ℝ), ∃ H > (0:ℝ),
      ∀ R D c₀ : ℝ, 0 ≤ D → ∃ n : ℕ, ∀ N ≥ n, ∀ (q : Chart) (b : Box) (cut : ℝ → ℝ),
      q.e = e → Tube b q cut u r R D c₀ →
        budget b q N c₀ ≤
          Real.exp (5*(2+multiplier N c₀)/c₀) * initialCost b q N c₀ H R := by
  obtain ⟨e,he,r₁,h₁,hg⟩ := branches i hu hd
  obtain ⟨r₂,h₂,H,hH,hM⟩ := envelope he hu
  refine ⟨e,he,min r₁ r₂,lt_min h₁ h₂,H,hH,?_⟩
  intro R D c₀ hD
  obtain ⟨C,hC,g⟩ := hg R D hD
  obtain ⟨n,hn⟩ := threshold C c₀
  obtain ⟨m,hm⟩ := exists_nat_gt ((10:ℝ)/9 * (2 + 6/5 * Weights.s₀ 3))
  refine ⟨max n m,?_⟩
  intro N hN q b cut hq ht
  subst e
  have hn' := hn N ((le_max_left _ _).trans hN)
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast (le_max_right n m).trans hN
  have hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3 := by linarith only [hm,hm']
  have hc : Controlled q.e u (min r₁ r₂) R D C :=
    fun he h hδ => g he h (hδ.trans (min_le_left _ _))
  have he' : Envelope q.e u (min r₁ r₂) H :=
    fun w hw => hM w (hw.trans (min_le_right _ _))
  exact ht.squares hc hC.le he' hH hn' hA

end MHDFourCusp.MHD.PressureWord.Top
end

import MHDFourCusp.PressureValue

/-!
# The positive-order pressure hierarchy

Use the geometric and value energies at every positive order. Use
the lower multiplier only below N and the corrected energy at N.
All terms are differentiated on the same strip and use the same
spatial minimum. The upper bound retains the actual geometric and
lower-row sources and the top-order source squares.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box totalDiv)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (lowWords topWords lowPower)
open Top (Tube μ Controlled Envelope Large)

abbrev Term := Word → ℝ → ℝ

def lower (N : ℕ) := (lowWords Index N).erase []

def positive (N : ℕ) := lower N ∪ topWords Index N

def weighted (b : Box) (q : Chart) (S : Finset Word) (E : Term) (t : ℝ) :=
  ∑ α ∈ S, μ b q t ^ (2 * lowPower 3 none α) * E α t

def first (b : Box) (q : Chart) : Term := fun α t =>
  b.mass (Value.density q α) t + b.mass (Geometry.current q α .t) t

def firstSource (b : Box) (q : Chart) : Term := fun α t =>
  μ b q t ^ (-(1:ℝ)/2) * (b.mass (Value.density q α) t + 2 * b.mass (Top.valueSq q α) t) +
  (b.mass (fun x => Geometry.product q α x + Geometry.coefficient q α x) t +
    b.collar (Geometry.current q α) t)

def wave (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) : Term :=
  fun α => (graph q cut ν).energy (field q α) b

def waveDamping (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν c : ℝ) : Term :=
  fun α => b.mass ((graph q cut ν).damping (field q α) c)

def waveSource (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν L : ℝ) : Term := fun α t =>
  let g := graph q cut ν
  b.mass (g.upper (field q α) (source q α) L) t + b.collar (g.current (field q α)) t

def energy (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (t : ℝ) :=
  weighted b q (positive N) (first b q) t + weighted b q (lower N) (wave b q cut ν) t +
    Top.total b q N t

def damping (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν c c₀ : ℝ) (N : ℕ) (t : ℝ) :=
  weighted b q (lower N) (waveDamping b q cut ν c) t + Top.damping b q N c₀ t

def loads (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν L c₀ H R : ℝ) (N : ℕ) (t : ℝ) :=
  weighted b q (positive N) (firstSource b q) t +
    weighted b q (lower N) (waveSource b q cut ν L) t +
    Top.forcingCost b q N c₀ H R t

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ H C t : ℝ}
  {ν δ c L : ℝ} {N : ℕ}

private theorem weight_rule (h : Time.Clock (μ b q) b.start b.stop c₀)
    {E W f : Term} {v : Word → ℝ} (ht : t ∈ Ico b.start b.stop)
    (hd : ∀ α, HasDerivWithinAt (E α) (v α) (Ici t) t)
    (he : ∀ α, 0 ≤ E α t) (hf : ∀ α, v α + W α t ≤ f α t)
    (S : Finset Word) :
    ∃ d, HasDerivWithinAt (weighted b q S E) d (Ici t) t ∧
      d + weighted b q S W t ≤ weighted b q S f t := by
  obtain ⟨a,ha,hf'⟩ := h.falls t ht
  have hm := h.pos t (Ico_subset_Icc_self ht)
  have hh := Differentiation.weighted_sum_right S (lowPower 3 none) E v hm ha
    (fun α _ => hd α)
  refine ⟨_,hh,?_⟩
  unfold weighted
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro α _
  have hw := (Real.rpow_pos_of_pos hm (2 * lowPower 3 none α)).le
  have hp : 0 ≤ lowPower 3 none α := Weights.b_nonneg _ _ _
  have hc := div_nonneg (h.rate.le.trans (le_neg.mpr hf')) hm.le
  have hl := mul_nonneg (mul_nonneg hp hc) (mul_nonneg hw (he α))
  linarith only [hl,mul_le_mul_of_nonneg_left (hf α) hw]

variable (h : Tube b q cut u r R D c₀)
include h

theorem first_nonneg (ht : t ∈ Icc b.start b.stop) (α : Word) : 0 ≤ first b q α t :=
  add_nonneg (PressureEnergy.Box.mass_nonneg (fun _ _ _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)) ht)
    (PressureEnergy.Box.mass_nonneg (fun s hs z hz => (h.smooth s hs z hz).geo_nonneg α) ht)

theorem first_rate (ht : t ∈ Ico b.start b.stop) (S : Finset Word) :
    ∃ d, HasDerivWithinAt (weighted b q S (first b q)) d (Ici t) t ∧
      d ≤ weighted b q S (firstSource b q) t := by
  have hi := Ico_subset_Icc_self ht
  let v := fun α => b.mass (Value.source q α) t +
    (b.mass (totalDiv (Geometry.current q α)) t + b.collar (Geometry.current q α) t)
  have hd (α) : HasDerivWithinAt (first b q α) (v α) (Ici t) t :=
    (h.value_rate ht α).add ((h.geometric α).rate ht)
  have hf (α) : v α + 0 ≤ firstSource b q α t := by
    have he : b.mass (totalDiv (Geometry.current q α)) t =
        b.mass (fun x => Geometry.product q α x + Geometry.coefficient q α x) t := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      exact fun z hz => congrArg (b.weight z * ·) ((h.smooth t hi z hz).geo_balance α)
    rw [add_zero]
    exact add_le_add (h.value_estimate hi α) (add_le_add he.le le_rfl)
  obtain ⟨d,hd',hl⟩ := weight_rule h.clock (W := fun _ _ => 0)
    ht hd (first_nonneg h hi) hf S
  exact ⟨d,hd',by simpa only [weighted,mul_zero,Finset.sum_const_zero,add_zero] using hl⟩

theorem wave_rate (a : Bounds b q cut ν δ c L)
    (ht : t ∈ Ico b.start b.stop) (S : Finset Word) :
    ∃ d, HasDerivWithinAt (weighted b q S (wave b q cut ν)) d (Ici t) t ∧
      d + weighted b q S (waveDamping b q cut ν c) t ≤
        weighted b q S (waveSource b q cut ν L) t := by
  refine weight_rule h.clock (v := fun α => (graph q cut ν).rate (field q α) b t)
    ht ?_ ?_ ?_ S
  · exact fun α => ((h.column α).differential a ht).1
  · exact fun α => ((h.column α).nonneg a (Ico_subset_Icc_self ht)).1
  · exact fun α => ((h.column α).differential a ht).2

theorem positive_sum {S : Finset Word} {E : Term} (ht : t ∈ Icc b.start b.stop)
    (he : ∀ α, 0 ≤ E α t) : 0 ≤ weighted b q S E t :=
  Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le (he α)

theorem nonneg (a : Bounds b q cut ν δ c L) (N : ℕ) (ht : t ∈ Icc b.start b.stop) :
    0 ≤ energy b q cut ν N t ∧ 0 ≤ damping b q cut ν c c₀ N t :=
  ⟨add_nonneg (add_nonneg (positive_sum h ht (first_nonneg h ht))
    (positive_sum h ht (fun α => ((h.column α).nonneg a ht).1))) (h.total_nonneg ht N),
    add_nonneg (positive_sum h ht (fun α => ((h.column α).nonneg a ht).2))
      (h.damping_nonneg N ht)⟩

theorem differential (a : Bounds b q cut ν δ c L)
    (g : Controlled q.e u r R D C) (hc : 0 ≤ C)
    (ge : Envelope q.e u r H) (hH : 0 < H) (hN : Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Ico b.start b.stop) :
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤
        (2 + Top.multiplier N c₀) * μ b q t ^ (-(4:ℝ)/5) * Top.total b q N t +
          loads b q cut ν L c₀ H R N t := by
  obtain ⟨d₁,h₁,he⟩ := first_rate h ht (positive N)
  obtain ⟨d₂,h₂,hf⟩ := wave_rate h a ht (lower N)
  obtain ⟨d₃,h₃,hg⟩ := h.differential g hc ge hH hN hA ht
  refine ⟨_,(h₁.add h₂).add h₃,?_⟩
  unfold damping loads
  linarith only [he,hf,hg]


theorem weighted_cont {S : Finset Word} {E : Term}
    (he : ∀ α, ContinuousOn (E α) (Icc b.start b.stop)) :
    ContinuousOn (weighted b q S E) (Icc b.start b.stop) :=
  continuousOn_finset_sum (f := fun α t => μ b q t ^ (2 * lowPower 3 none α) * E α t) _
    fun α _ => (h.clock.cont.rpow_const fun t ht => Or.inl (h.clock.pos t ht).ne').mul (he α)

theorem energy_cont (ν : ℝ) (N : ℕ) :
    ContinuousOn (energy b q cut ν N) (Icc b.start b.stop) := by
  have he (α : Word) : ContinuousOn (first b q α) (Icc b.start b.stop) :=
    (((h.values α).joint .t).mass_cont).add (((h.geometric α).joint .t).mass_cont)
  have hw (α : Word) : ContinuousOn (wave b q cut ν α) (Icc b.start b.stop) :=
    (((h.column α).strip ν).regular.joint .t).mass_cont
  exact ((weighted_cont h he).add (weighted_cont h hw)).add (h.total_cont N)

theorem damping_cont (ν c : ℝ) (N : ℕ) :
    ContinuousOn (damping b q cut ν c c₀ N) (Icc b.start b.stop) := by
  have hw (α : Word) : ContinuousOn (waveDamping b q cut ν c α) (Icc b.start b.stop) :=
    (((h.column α).strip ν).damping c).mass_cont
  exact (weighted_cont h hw).add (h.damping_cont N)

theorem loads_cont (ν L H : ℝ) (N : ℕ) :
    ContinuousOn (loads b q cut ν L c₀ H R N) (Icc b.start b.stop) := by
  have he (α : Word) : ContinuousOn (firstSource b q α) (Icc b.start b.stop) := by
    have hj : b.Joint (fun z => Geometry.product q α z + Geometry.coefficient q α z) := by
      refine ContinuousOn.congr (h.geometric α).total ?_
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      exact ((h.smooth s hs z hz).geo_balance α).symm
    exact ((h.clock.cont.rpow_const fun t ht => Or.inl (h.clock.pos t ht).ne').mul
      (((h.values α).joint .t).mass_cont.add
        (continuousOn_const.mul (h.value_moment α).mass_cont))).add
      (hj.mass_cont.add (h.geometric α).collar_cont)
  have hw (α : Word) : ContinuousOn (waveSource b q cut ν L α) (Icc b.start b.stop) :=
    ((h.column α).upper ν L).mass_cont.add (((h.column α).strip ν).regular.collar_cont)
  exact ((weighted_cont h he).add (weighted_cont h hw)).add (h.forcing_cont N H)

theorem uniform (a : Bounds b q cut ν δ c L)
    (g : Controlled q.e u r R D C) (hc : 0 ≤ C)
    (ge : Envelope q.e u r H) (hH : 0 < H) (hN : Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    {K B ε : ℝ} (hk : 0 ≤ K) (hi : energy b q cut ν N b.start ≤ B * ε^2)
    (hs : ∀ t ∈ Ico b.start b.stop, loads b q cut ν L c₀ H R N t ≤
      K * μ b q t ^ (-(9:ℝ)/10) * (energy b q cut ν N t + ε^2)) :
    energy b q cut ν N b.stop + (∫ t in b.start..b.stop, damping b q cut ν c c₀ N t) + ε^2 ≤
      Real.exp (10 * (2+Top.multiplier N c₀+K)/c₀) * (B+1) * ε^2 := by
  have hp : 0 ≤ 2+Top.multiplier N c₀ := add_nonneg (by norm_num) (h.multiplier_nonneg N)
  refine Dissipation.accumulate h.clock (add_nonneg hp hk) (energy_cont h ν N)
    (fun _ ht => (nonneg h a N ht).1) (damping_cont h ν c N)
    (fun _ ht => (nonneg h a N ht).2) hi ?_
  intro t ht
  obtain ⟨d,hd,he⟩ := differential h a g hc ge hH hN hA ht
  have ht' := Ico_subset_Icc_self ht
  have hw := Real.rpow_le_rpow_of_exponent_ge (h.clock.pos t ht') (h.mu_le_one ht')
    (show -(9:ℝ)/10 ≤ -(4:ℝ)/5 by norm_num)
  have hf : 0 ≤ weighted b q (positive N) (first b q) t := positive_sum h ht' (first_nonneg h ht')
  have hu : 0 ≤ weighted b q (lower N) (wave b q cut ν) t := positive_sum h ht'
    (fun α => ((h.column α).nonneg a ht').1)
  have hb : Top.total b q N t ≤ energy b q cut ν N t + ε^2 :=
    (le_add_of_nonneg_left (add_nonneg hf hu)).trans (le_add_of_nonneg_right (sq_nonneg ε))
  have hz := mul_le_mul (mul_le_mul_of_nonneg_left hw hp) hb (h.total_nonneg ht' N)
      (mul_nonneg hp (Real.rpow_pos_of_pos (h.clock.pos t ht') _).le)
  exact ⟨d,hd,he.trans ((add_le_add hz (hs t ht)).trans_eq (by ring))⟩


def baseEnergy (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (t : ℝ) :=
  weighted b q (positive N) (first b q) t + weighted b q (lower N) (wave b q cut ν) t

def baseCost (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν L : ℝ) (N : ℕ) (t : ℝ) :=
  weighted b q (positive N) (firstSource b q) t +
    weighted b q (lower N) (waveSource b q cut ν L) t

def allowance (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν L c₀ H R : ℝ) (N : ℕ) :=
  baseEnergy b q cut ν N b.start + (∫ t in b.start..b.stop, baseCost b q cut ν L N t) +
    Real.exp (5*(2+Top.multiplier N c₀)/c₀) * Top.initialCost b q N c₀ H R

def budget (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν c c₀ : ℝ) (N : ℕ) :=
  energy b q cut ν N b.stop + ∫ t in b.start..b.stop, damping b q cut ν c c₀ N t

theorem base_cont (ν L : ℝ) (N : ℕ) :
    ContinuousOn (baseEnergy b q cut ν N) (Icc b.start b.stop) ∧
    ContinuousOn (baseCost b q cut ν L N) (Icc b.start b.stop) := by
  constructor
  · refine ContinuousOn.congr ((energy_cont h ν N).sub (h.total_cont N)) ?_
    intro t _
    exact (add_sub_cancel_right _ _).symm
  · refine ContinuousOn.congr ((loads_cont h ν L 0 N).sub (h.forcing_cont N 0)) ?_
    intro t _
    exact (add_sub_cancel_right _ _).symm

theorem integrated (a : Bounds b q cut ν δ c L)
    (g : Controlled q.e u r R D C) (hc : 0 ≤ C)
    (ge : Envelope q.e u r H) (hH : 0 < H) (hN : Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) :
    budget b q cut ν c c₀ N ≤ allowance b q cut ν L c₀ H R N := by
  have hs := h.squares g hc ge hH hN hA
  have hc := base_cont h ν L N
  let W := weighted b q (lower N) (waveDamping b q cut ν c)
  have cw : ContinuousOn W (Icc b.start b.stop) := weighted_cont h
    (fun α => (((h.column α).strip ν).damping c).mass_cont)
  have hb := Top.integrate_right b.time hc.1 (hc.2.sub cw)
    (fun t ht => by
      obtain ⟨d₁,h₁,he⟩ := first_rate h ht (positive N)
      obtain ⟨d₂,h₂,hf⟩ := wave_rate h a ht (lower N)
      refine ⟨_,h₁.add h₂,le_sub_iff_add_le.mpr ?_⟩
      unfold baseCost W
      rw [add_assoc]
      exact add_le_add he hf)
  have iw : ContinuousOn W (uIcc b.start b.stop) := by rw [uIcc_of_le b.time]; exact cw
  have iu : ContinuousOn (baseCost b q cut ν L N) (uIcc b.start b.stop) := by
    rw [uIcc_of_le b.time]; exact hc.2
  have it : ContinuousOn (Top.damping b q N c₀) (uIcc b.start b.stop) := by
    rw [uIcc_of_le b.time]; exact h.damping_cont N
  rw [intervalIntegral.integral_sub iu.intervalIntegrable iw.intervalIntegrable] at hb
  change baseEnergy b q cut ν N b.stop + Top.total b q N b.stop +
    (∫ t in b.start..b.stop, W t + Top.damping b q N c₀ t) ≤ _
  rw [intervalIntegral.integral_add iw.intervalIntegrable it.intervalIntegrable]
  unfold allowance
  unfold Top.budget at hs
  linarith only [hs,hb]


omit h in
/-- Both the integrated estimate with signed input and the conditional
uniform estimate hold on one neighborhood, chosen before the order,
the pressure solution or its terminal time. -/
theorem pressure (i : Family) (hu : u ∈ oblique) {d : ℝ} (hd : d ≠ 0) :
    ∃ e : PressureRows.Eigen, e.Magnetosonic i u d ∧ ∃ r > (0:ℝ), ∃ H > (0:ℝ),
      ∀ R D c₀ : ℝ, 0 ≤ D → ∃ n : ℕ, ∀ N ≥ n, ∀ (q : Chart) (b : Box) (cut : ℝ → ℝ),
      q.e = e → Tube b q cut u r R D c₀ → ∀ ν δ c L, Bounds b q cut ν δ c L →
      budget b q cut ν c c₀ N ≤ allowance b q cut ν L c₀ H R N ∧
      ∀ K B ε : ℝ, 0 ≤ K → energy b q cut ν N b.start ≤ B * ε^2 →
        (∀ t ∈ Ico b.start b.stop, loads b q cut ν L c₀ H R N t ≤
          K * μ b q t ^ (-(9:ℝ)/10) * (energy b q cut ν N t + ε^2)) →
        budget b q cut ν c c₀ N + ε^2 ≤
          Real.exp (10 * (2+Top.multiplier N c₀+K)/c₀) * (B+1) * ε^2 := by
  obtain ⟨e,he,r₁,h₁,hg⟩ := Top.branches i hu hd
  obtain ⟨r₂,h₂,H,hH,hM⟩ := Top.envelope he hu
  refine ⟨e,he,min r₁ r₂,lt_min h₁ h₂,H,hH,?_⟩
  intro R D c₀ hD
  obtain ⟨C,hC,g⟩ := hg R D hD
  obtain ⟨n,hn⟩ := Top.threshold C c₀
  obtain ⟨m,hm⟩ := exists_nat_gt ((10:ℝ)/9 * (2 + 6/5 * Weights.s₀ 3))
  refine ⟨max n m,?_⟩
  intro N hN q b cut hq ht ν δ c L a
  subst e
  have hn' := hn N ((le_max_left _ _).trans hN)
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast (le_max_right n m).trans hN
  have hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3 := by linarith only [hm,hm']
  have hc : Controlled q.e u (min r₁ r₂) R D C :=
    fun he h hδ => g he h (hδ.trans (min_le_left _ _))
  have he' : Envelope q.e u (min r₁ r₂) H :=
    fun w hw => hM w (hw.trans (min_le_right _ _))
  exact ⟨integrated ht a hc hC.le he' hH hn' hA,fun _ _ _ hk hi hs =>
    uniform ht a hc hC.le he' hH hn' hA hk hi hs⟩

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

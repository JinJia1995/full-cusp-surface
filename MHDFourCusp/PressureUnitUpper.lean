import MHDFourCusp.PressureUnitVolume
import MHDFourCusp.PressureClosingCombined
import MHDFourCusp.SmallWeightHigh
import MHDFourCusp.PressureGeoFormScaled

/-! Local upper assembly: each raw cost is converted exactly once,
and the three different integrable clocks remain separate. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (UniformTest testedCost topWords lowPower)
open scoped ContDiff
open Cusp.Equivalence (Compare)
open Top (Tube μ Envelope Large)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H M_g : ℝ}

variable {P F G A S P₁ C₁ B C H₀ T Q₀ : ℝ}

variable (h : Tube b q cut u r R D c₀)
include h

theorem geo_sum_separated (g : UniformTest (symbols q.e) Top.form K M H)
    (v : StripNorm.GeoRange (symbols q.e) K D P)
    (s : StripNorm.GeoFormCost (symbols q.e) Top.form K D P F)
    (hF : 0 ≤ F) (hk : b.On (fun x => state q x ∈ K)) (e : EndSigns b q B)
    (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop) (N : ℕ) :
    geoSum b q N t ≤ μ b q t ^ (-(4:ℝ)/5) * energy b q cut ν N t +
       geoCost P F B * μ b q t ^ (-(1:ℝ)/2) * direct b q N t +
        sourceFactor M H (μ b q t) * errorSum b q N t := by
  have hm := h.clock.pos t ht
  have hh : geoSum b q N t ≤
      μ b q t ^ (-(4:ℝ)/5) * weighted b q (positive N) (first b q) t +
      sourceFactor M H (μ b q t) * errorSum b q N t +
      geoCost P F B * μ b q t ^ (-(1:ℝ)/2) * direct b q N t := by
    unfold geoSum errorSum direct weighted
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun β _ => ?_
    refine (mul_le_mul_of_nonneg_left (geo_mass h g v s hF hk e ht N β)
      (Real.rpow_pos_of_pos hm _).le).trans_eq ?_
    ring
  have hf : weighted b q (positive N) (first b q) t ≤ energy b q cut ν N t :=
    (le_add_of_nonneg_right (positive_sum h ht
      (fun β => ((h.column β).nonneg a ht).1))).trans (le_add_of_nonneg_right (h.total_nonneg ht N))
  have hf' := mul_le_mul_of_nonneg_left hf
    (Real.rpow_pos_of_pos hm (-(4:ℝ)/5)).le
  linarith only [hh,hf']

theorem budget_bound_same_power (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop) (N : ℕ) (A S : ℝ)
    (p : ℝ) {Q₀ : ℝ}
    (hmass : direct b q N t ≤ Q₀ * augmented b q cut ν N t) :
    μ b q t ^ p * valueBudget b q N A S t ≤
      (Products.cost N A S)^2 * (1+Q₀) *
        μ b q t ^ p * augmented b q cut ν N t := by
  have hv : vol b t ≤ augmented b q cut ν N t :=
    le_add_of_nonneg_right (nonneg h a N ht).1
  have h₁ : vol b t + direct b q N t ≤ (1+Q₀) * augmented b q cut ν N t := by
    linarith only [hv, hmass]
  have hm := h.clock.pos t ht
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (Real.rpow_pos_of_pos hm p).le
    (sq_nonneg (Products.cost N A S)))
  unfold valueBudget
  linarith only [h₂]

theorem correction_point_first (hs : Smooth q x) (hj : q.J x ≤ 1)
    (g : UniformTest (symbols q.e) Top.form K M H) (s : StripNorm.FirstRange (symbols q.e) K D P)
    (hk : state q x ∈ K) (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D)
    (N : ℕ) (α : Word) :
    correction q α x ≤ coefficientCost H P * raw q N α x := by
  have hv := s.bounds _ hk
  have hreg := hs.regular.smooth
  have hb : LocalOperator.Bounds (Top.c q x) ((Top.base q).change x) P := by
    refine ⟨hv.normal,hv.speed,hv.slope,hv.polar,hv.shift,hv.transverse,?_,?_,?_⟩
    · exact hs.partial_bound hreg.M hd hv.dM
    · exact fun j i => hs.partial_bound (hreg.transverse i) hd (hv.dC i) j
    · exact hs.partial_bound hreg.V hd hv.dV
  have ha (i : Fin 2) : part q (coeffSide q α i) x ≤
      H * LocalOperator.changeCost (Fin 2) P ^ 2 * raw q N α x :=
    PressureAlgebra.variation_square hb (g.form _ hk) hs.valid.positive.le hj
      (jet α (state q) x) (jet α q.Φ x) N α.length (.y i)
  rw [coefficientCost,mul_assoc,two_mul]
  exact add_le_add (ha 0) (ha 1)

theorem correction_paid_first (g : UniformTest (symbols q.e) Top.form K M H)
    (s : StripNorm.FirstRange (symbols q.e) K D P) (hk : b.On (fun x => state q x ∈ K))
    (N : ℕ) (ht : t ∈ Icc b.start b.stop) :
    weighted b q (lower N) (fun α => b.mass (correction q α)) t ≤
      coefficientCost H P * direct b q N t := by
  have hm := h.clock.pos t ht
  have he : weighted b q (lower N) (fun α => b.mass (raw q N α)) t ≤ direct b q N t :=
    weighted_inclusion Finset.subset_union_left
      (fun α => Box.mass_nonneg (fun t ht z hz => raw_pos (h.smooth _ ht _ hz) N α) ht) hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (coefficientCost_nonneg g.metric P))
  unfold weighted
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun α _ => ?_)
  rw [mul_left_comm (coefficientCost H P),← b.mass_const_mul (coefficientCost H P)]
  refine mul_le_mul_of_nonneg_left
    ((correction_joint h α).mass_le ((raw_joint h N α).const_mul _) ?_ ht)
    (Real.rpow_pos_of_pos hm _).le
  exact fun s' hs z hz => correction_point_first h (h.smooth _ hs _ hz)
    (h.upper _ hs _ hz) g s (hk _ hs _ hz) (h.derivative _ hs _ hz) N α

theorem lower_paid_mass (g : UniformTest (symbols q.e) Top.form K M_g H)
    (s : StripNorm.FirstRange (symbols q.e) K D P₁) (hk : b.On (fun x => state q x ∈ K))
    (N : ℕ) (ht : t ∈ Icc b.start b.stop) :
    weighted b q (lower N) (remaining b q cut ν) t ≤
      weighted b q (lower N) (lowerRest b q cut ν) t +
        2 * coefficientCost H P₁ * direct b q N t := by
  let V := fun α => b.mass (correction q α)
  let F₀ := 2 * μ b q t ^ ((9:ℝ)/10)
  have hm := h.clock.pos t ht
  have hh : 0 ≤ F₀ := mul_nonneg zero_le_two (Real.rpow_pos_of_pos hm _).le
  have hc := coefficientCost_nonneg g.metric P₁
  have hu := correction_paid_first h g s hk N ht
  have he : weighted b q (lower N) (remaining b q cut ν) t =
      weighted b q (lower N) (lowerRest b q cut ν) t + F₀ * weighted b q (lower N) V t := by
    unfold weighted
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro α _
    change w b q α t * (lowerRest b q cut ν α t + F₀ * V α t) = _
    rw [mul_add,mul_left_comm (w b q α t) F₀]
    rfl
  rw [he]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left hu hh).trans ?_
  have hr : μ b q t ^ ((9:ℝ)/10) ≤ 1 := by
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_ge hm
      (h.mu_le_one ht) (by norm_num : (0:ℝ) ≤ 9/10))
  have hF : F₀ ≤ 2 := by simpa only [F₀,mul_one] using mul_le_mul_of_nonneg_left hr zero_le_two
  have hd : 0 ≤ direct b q N t :=
    positive_sum h ht (fun α => Box.mass_nonneg
      (fun t ht z hz => raw_pos (h.smooth t ht z hz) N α) ht)
  exact (mul_le_mul_of_nonneg_right hF (mul_nonneg hc hd)).trans_eq (by ring)

theorem base_paid_units (g : UniformTest (symbols q.e) Top.form K M_g H)
    (v : StripNorm.GeoRange (symbols q.e) K D P)
    (s : StripNorm.GeoFormCost (symbols q.e) Top.form K D P F)
    (hF : 0 ≤ F) (z : StripNorm.FirstRange (symbols q.e) K D P₁)
    (hk : b.On (fun x => state q x ∈ K)) (e : EndSigns b q B)
    (a : Bounds b q cut ν δ c L) (ht : t ∈ Icc b.start b.stop) (hn : 0 < N)
    (ha : sliceSup b q N S t) (hv : valueCost q K N A) {Q₀ : ℝ}
    (hmass : direct b q N t ≤ Q₀ * augmented b q cut ν N t) :
    weighted b q (positive N) (valueLeft b q) t +
      weighted b q (lower N) (remaining b q cut ν) t ≤
      (familyValue N A S * (1+Q₀)) * μ b q t ^ (-(1:ℝ)/2) *
        augmented b q cut ν N t +
      geoCost P F B * μ b q t ^ (-(1:ℝ)/2) * direct b q N t +
      μ b q t ^ (-(4:ℝ)/5) * energy b q cut ν N t +
      (2 * coefficientCost H P₁ * Q₀) * augmented b q cut ν N t + baseRest b q cut ν M_g H N t := by
  have hm := h.clock.pos t ht
  have h₁ := mul_le_mul_of_nonneg_left (value_sum h ht hn ha hv hk)
    (mul_nonneg (Real.rpow_pos_of_pos hm (-(1:ℝ)/2)).le zero_le_two)
  have h₂ := mul_le_mul_of_nonneg_left
    (budget_bound_same_power h a ht N A S (-(1:ℝ)/2) hmass)
    (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) (positive N).card))
  have h₃ := geo_sum_separated h g v s hF hk e a ht N
  have h₄ := lower_paid_mass (ν := ν) h g z hk N ht
  have h₆ := mul_le_mul_of_nonneg_left hmass (mul_nonneg zero_le_two
    (coefficientCost_nonneg g.metric P₁))
  rw [split_left]
  unfold familyValue baseRest geoRest
  linarith only [h₁,h₂,h₃,h₄,h₆]
def exchangePriceAt (N : ℕ) (c₀ H₀ R A S Q₀ : ℝ) :=
  (topWords Index N).card * (Top.multiplier N c₀ * Top.gainCost H₀ R) *
    (2 * (Products.cost N A S)^2 * (1+Q₀))

theorem exchange_paid_units (hk : b.On (fun x => state q x ∈ K))
    (a : Bounds b q cut ν δ c L) (hH : 0 < H₀)
    (ht : t ∈ Icc b.start b.stop) (hn : 0 < N)
    (ha : sliceSup b q N S t) (hv : valueCost q K N A) {Q₀ : ℝ}
    (hmass : direct b q N t ≤ Q₀ * augmented b q cut ν N t) :
    μ b q t ^ (-(4:ℝ)/5) * (∑ α ∈ topWords Index N,
      Recovery.dataRest b q N B M H T 1 c₀ H₀ R α t) ≤
    exchangePriceAt N c₀ H₀ R A S Q₀ * μ b q t ^ (-(4:ℝ)/5) * augmented b q cut ν N t +
    μ b q t ^ (-(4:ℝ)/5) * ((∑ α ∈ topWords Index N, topTerm b q N B M H T 1 α t) +
      topCollar b q N t) := by
  let Λ := Top.multiplier N c₀ * Top.gainCost H₀ R
  have hG : 0 ≤ Λ := mul_nonneg (h.multiplier_nonneg N) (Top.gainCost_nonneg hH.le _)
  have h₁ : (∑ α ∈ topWords Index N, Recovery.dataRest b q N B M H T 1 c₀ H₀ R α t) ≤
      ((topWords Index N).card : ℝ) * (Λ * (2 * valueBudget b q N A S t)) +
        ((∑ α ∈ topWords Index N, topTerm b q N B M H T 1 α t) + topCollar b q N t) := by
    unfold topCollar
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α hα => ?_
    have hu := mul_le_mul_of_nonneg_left (shifted_mass h ht hn ha hv hk hα) hG
    unfold Recovery.dataRest topTerm
    dsimp only [Λ] at hu ⊢
    linarith only [hu]
  have h₂ := mul_le_mul_of_nonneg_left (budget_bound_same_power h a ht N A S (-(4:ℝ)/5) hmass)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (topWords Index N).card) (mul_nonneg hG zero_le_two))
  refine (mul_le_mul_of_nonneg_left h₁ (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  unfold exchangePriceAt
  dsimp only [Λ] at h₂ ⊢
  linarith only [h₂]


open Recovery.Product (Slope Uniform topCost errorCost)

theorem accounted_on_units {C₀ Q₀ : ℝ}
    (a : Bounds b q cut ν δ c L) (g : UniformTest (symbols q.e) Top.form K M_g H)
    (hk : b.On (fun x => state q x ∈ K))
    (unit : Recovery.UnitDensity b q B M H) (src : Recovery.SourceOn b q M H)
    (hit : Recovery.HitOn b q T) (hstate : 0 ≤ Recovery.stateCost M H) (hgeo : 0 ≤ Recovery.geoCost M H)
    (w₀ : Top.ControlledOn b q C₀) (hc : 0 ≤ C₀)
    (ge : Top.Envelope q.e u r H₀) (hH : 0 < H₀) (hN : Top.Large N C₀ c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hn : 2 ≤ N)
    (v : StripNorm.GeoRange (symbols q.e) K D P)
    (s : StripNorm.GeoFormCost (symbols q.e) Top.form K D P F)
    (hF : 0 ≤ F) (z : StripNorm.FirstRange (symbols q.e) K D P₁) (e : EndSigns b q G)
    (hv : valueCost q K N A)
    (ht : t ∈ Ico b.start b.stop) (ha : sliceSup b q N S t)
    (hmass : direct b q N t ≤ Q₀ * augmented b q cut ν N t) :
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤ rate N c₀ L * μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t +
        (1 + Recovery.surcharge N B M H T 1 + exchangePriceAt N c₀ H₀ R A S Q₀) *
          μ b q t ^ (-(4:ℝ)/5) * augmented b q cut ν N t +
        (familyValue N A S * (1+Q₀)) * μ b q t ^ (-(1:ℝ)/2) * augmented b q cut ν N t +
        geoCost P F G * μ b q t ^ (-(1:ℝ)/2) * direct b q N t +
        (2 * coefficientCost H P₁ * Q₀) * augmented b q cut ν N t + rest_units b q cut N ν B M H M_g T t := by
  obtain ⟨d,hd,he⟩ := reduced_on h a w₀ hc ge hH hN hA ht
  have hi := Ico_subset_Icc_self ht
  have hm := h.clock.pos t hi
  have h₁ := Recovery.remainder_le_units h a unit hstate hgeo hit src hi hn H₀
  have h₂ := base_paid_units h g v s hF z hk e a hi (by omega) ha hv hmass
  have h₃ := exchange_paid_units (B := B) (M := M) (H := H) (T := T) h hk a hH hi (by omega) ha hv hmass
  have h₄ := mul_le_mul_of_nonneg_left (vol_pos b hi)
    (mul_nonneg (rate_pos h a N) (Real.rpow_pos_of_pos hm (-(9:ℝ)/10)).le)
  have hsurcharge : 0 ≤ Recovery.surcharge N B M H T 1 := by
    unfold Recovery.surcharge Recovery.coefficient Recovery.hitFactor Recovery.cost
    have hf := Recovery.fineFactor_nonneg M H
    positivity
  have h₅ := mul_le_mul_of_nonneg_left (vol_pos b hi)
    (mul_nonneg (add_nonneg zero_le_one hsurcharge)
      (Real.rpow_pos_of_pos hm (-(4:ℝ)/5)).le)
  refine ⟨d,hd,?_⟩
  unfold Recovery.residualCost at h₁
  unfold rest_units
  unfold augmented at h₂ h₃ ⊢
  linarith only [he,h₁,h₂,h₃,h₄,h₅]

theorem accounted_local_units {C₀ Q₀ : ℝ}
    (a : Bounds b q cut ν δ c L) (g : UniformTest (symbols q.e) Top.form K M_g H)
    (hk : b.On (fun x => state q x ∈ K))
    (unit : Recovery.UnitDensity b q B M H) (src : Recovery.SourceOn b q M H)
    (hit : Recovery.HitOn b q T) (hstate : 0 ≤ Recovery.stateCost M H) (hgeo₀ : 0 ≤ Recovery.geoCost M H)
    (hQ₀ : 0 ≤ Q₀)
    (w₀ : Top.ControlledOn b q C₀) (hc : 0 ≤ C₀)
    (ge : Top.Envelope q.e u r H₀) (hH : 0 < H₀) (hN : Top.Large N C₀ c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hn : 2 ≤ N)
    (v : StripNorm.GeoRange (symbols q.e) K D P)
    (s : StripNorm.GeoFormCost (symbols q.e) Top.form K D P F)
    (hF : 0 ≤ F) (z : StripNorm.FirstRange (symbols q.e) K D P₁) (e : EndSigns b q G)
    (hv : valueCost q K N A) (p : Uniform q.e K N (bigBound S R G L) T)
    (ht : t ∈ Ico b.start b.stop) (ha : sliceSup b q N S t)
    (hmass : direct b q N t ≤ Q₀ * augmented b q cut ν N t) :
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤
        rate N c₀ L * μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t +
        (1 + Recovery.surcharge N B M H T 1 + exchangePriceAt N c₀ H₀ R A S Q₀ +
          volumePrice_units N (bigBound S R G L) T B M H M_g Q₀) *
          μ b q t ^ (-(4:ℝ)/5) * augmented b q cut ν N t +
        (familyValue N A S * (1+Q₀) + geoCost P F G * Q₀ +
          2 * coefficientCost H P₁ * Q₀) *
          μ b q t ^ (-(1:ℝ)/2) * augmented b q cut ν N t +
        unpaid b q cut ν N t := by
  obtain ⟨d, hd, he⟩ :=
    accounted_on_units h a g hk unit src hit hstate hgeo₀ w₀ hc ge hH hN hA hn v s hF z e hv ht ha hmass
  have hi := Ico_subset_Icc_self ht
  have hvol := volume_paid_units (B := B) (M_g := M_g) h a e p hk src hi hn ha hA hmass
  have hm := h.clock.pos t hi
  have hcost : 0 ≤ geoCost P F G :=
    GeometryCost.multiplier_nonneg _ s.nonneg hF (Real.sqrt_nonneg _)
  have hgeo := mul_le_mul_of_nonneg_left hmass
    (mul_nonneg hcost (Real.rpow_pos_of_pos hm (-(1:ℝ)/2)).le)
  have hr : 1 ≤ μ b q t ^ (-(1:ℝ)/2) := by
    calc
      1 = μ b q t ^ (0:ℝ) := (Real.rpow_zero _).symm
      _ ≤ μ b q t ^ (-(1:ℝ)/2) :=
        Real.rpow_le_rpow_of_exponent_ge hm (h.mu_le_one hi) (by norm_num)
  have haug : 0 ≤ augmented b q cut ν N t := add_nonneg (vol_pos b hi) (nonneg h a N hi).1
  have hlow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (mul_nonneg (mul_nonneg zero_le_two (coefficientCost_nonneg g.metric P₁))
      hQ₀)) haug
  rw [mul_one] at hlow
  exact ⟨d, hd, by linarith only [he, hvol, hgeo, hlow]⟩

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.accounted_local_units

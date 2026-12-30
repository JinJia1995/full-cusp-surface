import MHDFourCusp.SmallDensityColumns
import MHDFourCusp.PressureDensity

/-!
# Two-sided energy comparison in the fixed pressure unit

The transformed coefficient has the same spacing. Its row evaluates
the transformed polarization to one and annihilates every commuted
residual. Hence the comparison on the fixed compact set applies with
its original constant, simultaneously at every scale and every order.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallDensity
open Cusp
open PressureRows (Chart Eigen)
open LowerMatrix (normalized)
open Cusp.Equivalence (Compare)
open StripNorm (testedCost UniformTest testedDensity)
open SmallFrozen (Coeff scaleCoeff)
open PressureEnergy.Solution (graph)

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν ε M H : ℝ} {e : Eigen} {K : Set Q}

theorem chart_coeff (he : ε ≠ 0) (heq : q.e = e.scaled ε)
    (hr : (symbols e).RegularAt (normalized ε (state q x))) :
    Top.c q x = scaleCoeff ε ((symbols e).coeff (normalized ε (state q x))) := by
  change (symbols q.e).coeff (state q x) = _
  have h := SmallFrozen.coeff_scale he hr
  have hz : SmallFrozen.scaleQ ε (normalized ε (state q x)) = state q x := by
    simp only [SmallFrozen.scaleQ,normalized,smul_inv_smul₀ he]
  rw [hz] at h
  rw [heq]
  exact h

private theorem label_scaled (he : ε ≠ 0) (c : Coeff) (v : State) :
    (scaleCoeff ε c).ℓ (ε • v) = c.ℓ v := by
  change ε⁻¹ * c.ℓ (ε • v) = _
  rw [map_smul,smul_eq_mul,inv_mul_cancel_left₀ he]

private theorem unscale_zero (he : ε ≠ 0) (c : Coeff) (v : State)
    (h : (scaleCoeff ε c).ℓ v = 0) : c.ℓ v = 0 :=
  (mul_eq_zero.mp (show ε⁻¹ * c.ℓ v = 0 from h)).resolve_left (inv_ne_zero he)


private theorem uniform_scaled_compare {m : Normal.Symbols (Fin 2) State}
    {S : Q → LocalEnergy.Form State} (g : UniformTest m S K M H) {z : Q}
    (hk : z ∈ K) (he : ε ≠ 0) (N n : ℕ) (w : Q) (p : ℝ)
    (hJ : 0 < (m.coeff z).J) (h₁ : (m.coeff z).J ≤ 1)
    (hR : (scaleCoeff ε (m.coeff z)).ℓ (scaleCoeff ε (m.coeff z)).R = 1)
    (hV : (scaleCoeff ε (m.coeff z)).ℓ (scaleCoeff ε (m.coeff z)).V = 0)
    (hv : (scaleCoeff ε (m.coeff z)).ℓ w.2.2.1 = 0)
    (hw : ∀ j, (scaleCoeff ε (m.coeff z)).ℓ (w.2.2.2 j) = 0)
    (hi : ∀ i, (scaleCoeff ε (m.coeff z)).ℓ ((scaleCoeff ε (m.coeff z)).Ri i) = 0) :
    Compare (testedCost M H)
      (testedDensity N n (scaleCoeff ε (m.coeff z)) (S z) 0 w p)
      (StripNorm.density N n (m.coeff z).J (scaled ε w) p) := by
  let c := m.coeff z
  obtain ⟨a,ha,hb⟩ := g.estimates
  obtain ⟨hb',hl⟩ := hb _ hk hJ.le h₁
  rw [tested_eq]
  refine StripNorm.tested_compare N n (scaled ε w) p hb' ha hl hJ h₁
    ((label_scaled he c c.R).symm.trans hR)
    ((label_scaled he c c.V).symm.trans hV) (unscale_zero he c _ hv)
    (fun j => unscale_zero he c _ (hw j))
    (fun i => (label_scaled he c (c.Ri i)).symm.trans (hi i))
    (g.slopes _ hk) (g.form _ hk) ?_
  apply StripNorm.test_range
  intro v
  rw [zero_mul,abs_zero]
  exact div_nonneg (StripNorm.form_nonneg (g.form _ hk) v) (by norm_num)

/-- A packed word need not be differentiated in the original clock.
Only the actual coefficient and the two fixed projection constraints enter
the pointwise comparison. -/
theorem test_packed_raw (hv : q.Valid x) (hj : q.J x ≤ 1) (he : 0 < ε)
    (heq : q.e = e.scaled ε) (g : UniformTest (symbols e) Top.form K M H)
    (hk : normalized ε (state q x) ∈ K) (N n : ℕ) (w : Q) (p : ℝ)
    (hvW : (Top.c q x).ℓ w.2.2.1 = 0)
    (hwW : ∀ j, (Top.c q x).ℓ (w.2.2.2 j) = 0) :
    Compare (testedCost M H)
      (testedDensity N n (Top.c q x) (Top.A q x) 0 w p)
      (StripNorm.density N n (q.J x) (scaled ε w) p) := by
  let z := normalized ε (state q x)
  let c := (symbols e).coeff z
  have hc : Top.c q x = scaleCoeff ε c := chart_coeff he.ne' heq (g.regular _ hk)
  have hR : (Top.c q x).ℓ (Top.c q x).R = 1 := hv.base.normalized
  have hV : (Top.c q x).ℓ (Top.c q x).V = 0 := hv.base.residual
  have hi : ∀ i, (Top.c q x).ℓ ((Top.c q x).Ri i) = 0 := fun i => (hv.slope i).1
  rw [hc] at hR hV hi hvW hwW
  rw [hc]
  exact uniform_scaled_compare g hk he.ne' N n w p
    hv.positive hj hR hV hvW hwW hi

theorem test_raw (hs : Smooth q x) (hj : q.J x ≤ 1) (he : 0 < ε)
    (heq : q.e = e.scaled ε) (g : UniformTest (symbols e) Top.form K M H)
    (hk : normalized ε (state q x) ∈ K) (N : ℕ) (α : Word) :
    Compare (testedCost M H)
      (testedDensity N α.length (Top.c q x) (Top.A q x) 0
        (jet α (state q) x) (jet α q.Φ x)) (raw ε q N α x) := by
  let z := normalized ε (state q x)
  let c := (symbols e).coeff z
  let w := jet α (state q) x
  have hc : Top.c q x = scaleCoeff ε c := chart_coeff he.ne' heq (g.regular _ hk)
  have hR : (Top.c q x).ℓ (Top.c q x).R = 1 := hs.valid.base.normalized
  have hV : (Top.c q x).ℓ (Top.c q x).V = 0 := hs.valid.base.residual
  have hi : ∀ i, (Top.c q x).ℓ ((Top.c q x).Ri i) = 0 := fun i => (hs.valid.slope i).1
  have hv : (Top.c q x).ℓ w.2.2.1 = 0 := hs.gauge_V α
  have hw : ∀ j, (Top.c q x).ℓ (w.2.2.2 j) = 0 := hs.gauge_W α
  rw [hc] at hR hV hi hv hw
  rw [hc]
  exact uniform_scaled_compare g hk he.ne' N α.length w (jet α q.Φ x)
    hs.valid.positive hj hR hV hv hw hi

theorem at_point (hs : Smooth q x) (hj : q.J x ≤ 1) (he : 0 < ε)
    (heq : q.e = e.scaled ε) (g : UniformTest (symbols e) Top.form K M H)
    (hk : normalized ε (state q x) ∈ K) (N : ℕ) (α : Word)
    (hc : let v := field q α
          let f := graph q cut ν
          1/2 * f.reference v x ≤ f.current v .t x ∧
            f.current v .t x ≤ 3/2 * f.reference v x) :
    Compare (Hierarchy.constant M H) (Hierarchy.measured q cut ν N α x)
      (raw ε q N α x) := by
  refine Compare.trans (K := 2) ?_ (test_raw hs hj he heq g hk N α)
  let w := jet α (state q) x
  let p := jet α q.Φ x
  have hu : jet α q.U x = w.1 :=
    jet_linear hs.packed (ContinuousLinearMap.fst ℝ State
      ((ℝ × PressureRows.Slopes) × State × (Fin 2 → State))) α
  have hv : ‖w.1‖^2 + p^2 = Value.density q α x := by
    rw [Value.density,hu,Real.norm_eq_abs,sq_abs]
  unfold Hierarchy.measured testedDensity
  rw [hv]
  have hn : 0 ≤ Value.density q α x + Geometry.current q α .t x :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hs.geo_nonneg α)
  by_cases ht : α.length = N
  · rw [if_pos ht,Top.density]
    simp only [StripNorm.testVector, StripNorm.transverseColumns, if_pos ht]
    have hn' : 0 ≤ q.J x * Top.normSq q α x :=
      mul_nonneg hs.valid.positive.le (add_nonneg
        (ConeSpeed.metric_nonneg hs.valid.ambient _)
        (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg hs.valid.ambient _))
    have h : Compare 2 (q.J x * Top.normSq q α x) (q.J x * Top.normSq q α x) :=
      ⟨by norm_num,by linarith only [hn'],by linarith only [hn']⟩
    exact h.add_left hn
  · simp only [StripNorm.testVector, StripNorm.transverseColumns, if_neg ht, zero_smul, sub_zero]
    let f := graph q cut ν
    have h : Compare 2 (f.current (field q α) .t x) (f.reference (field q α) x) := by
      change 1/2 * f.reference (field q α) x ≤ f.current (field q α) .t x ∧
        f.current (field q α) .t x ≤ 3/2 * f.reference (field q α) x at hc
      exact ⟨by norm_num,by linarith only [hc.1,hc.2],by linarith only [hc.1]⟩
    exact h.add_left hn

end MHDFourCusp.MHD.PressureWord.SmallDensity
end

import MHDFourCusp.TiltedCollarPosition
import MHDFourCusp.TiltedCurlScaled

/-! The cutoff is removed using the full packed collar mass. This
includes the position and the top transverse inverse-spacing square,
not just the collar flux of the commuted equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set MeasureTheory
open PressureRows (Chart Eigen Args)
open PressureEnergy (Box event)
open Recovery.Product (pulledScaledDensity pulledScaledRaw pulledStateJet pulledPositionJet)
open scoped ContDiff

private theorem sq_norm_le_sq {E : Type} [NormedAddCommGroup E] {v : E} {B : ℝ}
    (h : ‖v‖ ≤ B) : ‖v‖^2 ≤ B^2 :=
  pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem two_sq_bound {E : Type} [NormedAddCommGroup E]
    {v : Fin 2 → E} {B : ℝ} (h : ‖v‖ ≤ B) : Equivalence.sq v ≤ 2*B^2 := by
  have hb : 0 ≤ B := (norm_nonneg _).trans h
  have hv (i : Fin 2) : ‖v i‖^2 ≤ B^2 :=
    sq_norm_le_sq ((pi_norm_le_iff_of_nonneg hb).mp h i)
  rw [Equivalence.sq,Fin.sum_univ_two,two_mul]
  exact add_le_add (hv 0) (hv 1)

private theorem scaled_norm_le (ε : ℝ) (he : ε ∈ Icc 0 1) (w : Q) :
    ‖SmallDensity.scaled ε w‖ ≤ ‖w‖ := by
  have h : ‖ε • w.2.1‖ ≤ ‖w.2.1‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he.1]
    exact mul_le_of_le_one_left (norm_nonneg _) he.2
  change max ‖w.1‖ (max ‖ε • w.2.1‖ ‖w.2.2‖) ≤
    max ‖w.1‖ (max ‖w.2.1‖ ‖w.2.2‖)
  exact max_le_max le_rfl (max_le_max h le_rfl)

private theorem collar_raw_density_bound {ε J d B : ℝ} {N n : ℕ} {w : Q} {p : ℝ}
    (he : ε ∈ Icc 0 1) (hd : 0 < d) (hj : J ∈ Icc d d⁻¹)
    (hw : ‖w‖ ≤ B) (hp : ‖p‖ ≤ B) :
    StripNorm.density N n J (SmallDensity.scaled ε w) p ≤ (5+5*d⁻¹)*B^2 := by
  let v := SmallDensity.scaled ε w
  have h := (scaled_norm_le ε he w).trans hw
  have hU : ‖v.1‖ ≤ B := (le_max_left _ _).trans h
  have hRest : ‖v.2‖ ≤ B := (le_max_right _ _).trans h
  have hGeom : ‖v.2.1‖ ≤ B := (le_max_left _ _).trans hRest
  have hRes : ‖v.2.2‖ ≤ B := (le_max_right _ _).trans hRest
  have hJ : ‖v.2.1.1‖ ≤ B := (le_max_left _ _).trans hGeom
  have hK : ‖v.2.1.2‖ ≤ B := (le_max_right _ _).trans hGeom
  have hV : ‖v.2.2.1‖ ≤ B := (le_max_left _ _).trans hRes
  have hW : ‖v.2.2.2‖ ≤ B := (le_max_right _ _).trans hRes
  have hbase : StripNorm.base v p ≤ 5*B^2 := by
    have hP := sq_norm_le_sq hp
    have hSpacing := sq_norm_le_sq hJ
    rw [Real.norm_eq_abs,sq_abs] at hP hSpacing
    unfold StripNorm.base
    linarith only [sq_norm_le_sq hU,hP,hSpacing,two_sq_bound hK]
  have hstate : StripNorm.state v ≤ 3*B^2 := by
    unfold StripNorm.state
    linarith only [sq_norm_le_sq hV,two_sq_bound hW]
  have hpos := hd.trans_le hj.1
  have hregular : J * StripNorm.state v ≤ d⁻¹ * (3*B^2) :=
    mul_le_mul hj.2 hstate (StripNorm.state_nonneg _) (inv_nonneg.mpr hd.le)
  have hinv : (if n = N then Equivalence.sq v.2.1.2 / J else 0) ≤ d⁻¹ * (2*B^2) := by
    split
    · rw [div_eq_inv_mul]
      exact mul_le_mul ((inv_le_inv₀ hpos hd).mpr hj.1) (two_sq_bound hK)
        (Equivalence.sq_nonnegative _) (inv_nonneg.mpr hd.le)
    · exact mul_nonneg (inv_nonneg.mpr hd.le) (by positivity)
  unfold StripNorm.density
  change StripNorm.base v p + J*StripNorm.state v + _ ≤ _
  calc
    _ ≤ 5*B^2 + d⁻¹*(3*B^2) + d⁻¹*(2*B^2) := add_le_add (add_le_add hbase hregular) hinv
    _ = _ := by ring

theorem pulled_scaled_density_regular_collar {q : Chart} {F : Point → Point}
    {ε m d B : ℝ} {N : ℕ} {x : Point} (he : ε ∈ Icc 0 1)
    (hm : m ∈ Ioc 0 1) (hN : 0 < N) (hd : 0 < d) (hj : 0 < q.J (F x))
    (hfloor : d ≤ q.J (F x)) (hceil : q.J (F x) ≤ d⁻¹)
    (hword : ∀ α : Word, 0 < α.length → α.length ≤ N →
      ‖pulledStateJet q F α x‖ ≤ B ∧ ‖pulledPositionJet q F α x‖ ≤ B) :
    pulledScaledDensity q F ε N m x ≤ (Hierarchy.positive N).card * ((5+5*d⁻¹)*B^2) := by
  classical
  unfold pulledScaledDensity
  calc
    _ ≤ ∑ α ∈ Hierarchy.positive N, ((5+5*d⁻¹)*B^2) := by
      apply Finset.sum_le_sum
      intro α hα
      have ha : 0 < α.length ∧ α.length ≤ N := by
        rcases Finset.mem_union.mp hα with hl | ht
        · exact ⟨List.length_pos_iff.mpr (Finset.mem_erase.mp hl).1, (Hierarchy.below hl).le⟩
        · rw [StripNorm.mem_topWords.mp ht]
          exact ⟨hN, le_rfl⟩
      obtain ⟨hS,hX⟩ := hword α ha.1 ha.2
      have hraw : 0 ≤ pulledScaledRaw q F ε N α x :=
        (StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hj.le)
      have hw : m^(2 * Recovery.Product.power α) ≤ 1 := by
        rw [← Real.rpow_zero m]
        exact Real.rpow_le_rpow_of_exponent_ge hm.1 hm.2
          (mul_nonneg (by norm_num) (Recovery.Product.power_nonneg α))
      exact (mul_le_of_le_one_left hraw hw).trans
        (collar_raw_density_bound he hd ⟨hfloor,hceil⟩ hS hX)
    _ = _ := by simp

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set MeasureTheory Ordinary
open PressureRows (Chart Eigen Args)
open Recovery.Product (pulledScaledDensity)
open scoped ContDiff

theorem affine_exterior_scaled_density
    {S : Type} {q : S → Chart} {x : S → Point} {ε : S → ℝ}
    {e : Eigen} {K : Set Args} {N : ℕ} {d : ℝ}
    (t : S → Point →L[ℝ] ℝ) (d₀ : S → Point) (g : S → Point → ℝ)
    (hN : 0 < N) (hd : 0 < d) (hK : IsCompact K)
    (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (ha : ∀ p, ε p ∈ Ioc (0:ℝ) 1) (hE : ∀ p, (q p).e = e.scaled (ε p))
    (hS : ∀ p, Smooth (q p) (affineClock (t p) (d₀ p) (g p) (x p)))
    (harg : ∀ p, (q p).args (affineClock (t p) (d₀ p) (g p) (x p)) ∈ K)
    (hdn : ∀ p, d ≤ (q p).normalLabel ((q p).graph (affineClock (t p) (d₀ p) (g p) (x p))))
    (hF : SmoothJetBound (fun p => (q p).graph (affineClock (t p) (d₀ p) (g p) (x p))) (N+1)
      (fun p => Chart.normalizedState (ε p) (q p).u))
    (hclock : PositiveJetBound x N (fun p => affineClock (t p) (d₀ p) (g p))) :
    ∃ C ≥ (0:ℝ), ∀ p m, m ∈ Ioc (0:ℝ) 1 →
      pulledScaledDensity (q p) (affineClock (t p) (d₀ p) (g p)) (ε p) N m (x p) ≤ C := by
  let F := fun p => affineClock (t p) (d₀ p) (g p)
  let y := fun p => (q p).graph (F p (x p))
  obtain ⟨A,hA,hState⟩ :=
    (tilted_exterior_pressure_words_positive_clock t d₀ g hd hK he ha hE hS harg hdn hF hclock).all_words
  obtain ⟨X,hX,hPos⟩ := exterior_tilted_position_words t d₀ g hd hE hS hdn hF hclock
  obtain ⟨M,hM,hAt⟩ := ((hF.diff (some 0)).linear e.ℓ).2 [] (by simp)
  let B := max A X
  let R := max 1 M
  let j := min d R⁻¹
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hj : 0 < j := lt_min hd (inv_pos.mpr hR)
  refine ⟨(Hierarchy.positive N).card * ((5+5*j⁻¹)*B^2), by positivity, ?_⟩
  intro p m hm
  have hn := Chart.normalLabel_inv (hS p).valid
  have hD := Chart.normalLabel_scaled (hE p) ((hS p).physical.differentiableAt (by simp))
  have hD' := hD
  change (q p).normalLabel (y p) = e.ℓ
    (step (some 0) (Chart.normalizedState (ε p) (q p).u) (y p)) at hD'
  have hAt' : ‖e.ℓ (step (some 0) (Chart.normalizedState (ε p) (q p).u) (y p))‖ ≤ M :=
    hAt p
  rw [← hD', Real.norm_eq_abs, abs_of_nonneg (hd.le.trans (hdn p))] at hAt'
  have hpos := (hS p).valid.positive
  have hInvUpper : ((q p).J (F p (x p)))⁻¹ ≤ R := by
    rw [← hn]
    exact hAt'.trans (le_max_right _ _)
  have hjLower : j ≤ (q p).J (F p (x p)) := by
    refine (min_le_right _ _).trans ?_
    have h := (inv_le_inv₀ hR (inv_pos.mpr hpos)).mpr hInvUpper
    simpa only [inv_inv] using h
  have hjUpper : (q p).J (F p (x p)) ≤ j⁻¹ := by
    have hJ : j ≤ ((q p).J (F p (x p)))⁻¹ := by
      rw [← hn]
      exact (min_le_left _ _).trans (hdn p)
    have h := (inv_le_inv₀ (inv_pos.mpr hpos) hj).mpr hJ
    simpa only [inv_inv] using h
  exact pulled_scaled_density_regular_collar ⟨(ha p).1.le,(ha p).2⟩ hm hN hj hpos
    hjLower hjUpper (fun α hα hLen => ⟨(hState α hLen p).trans (le_max_left _ _),
      (hPos α hα hLen p).trans (le_max_right _ _)⟩)

end MHDFourCusp.MHD.PressureWord.Top

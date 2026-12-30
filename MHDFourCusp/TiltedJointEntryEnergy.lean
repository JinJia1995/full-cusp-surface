import MHDFourCusp.TiltedMassRegularity
import MHDFourCusp.TiltedColumnBalance
import MHDFourCusp.SmallDensity
import MHDFourCusp.ClockVariationCell

/-!
# Initial cost on a thin tilted cell

At time zero the clock slopes vanish.  The columns, however, are the
jets of the *pulled* solution, not jets in the native clock.  We work
with the three native time currents on these columns.  The proof uses
no positive-time bound, no fixed spacing floor and no comparison of
the initial energy with a later trial energy.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set MeasureTheory Filter Topology
open PressureEnergy (Box Flux Col event)
open PressureRows (Chart Eigen Axis dy)
open Recovery.Product
open StripNorm (topWords testedCost)
open CartesianEnergy (bottom top)
open MHDFourCusp.Terminal.ClockVariation (cutoff)
open scoped ContDiff

private theorem pair_sq {X : Type*} [NormedAddCommGroup X]
    {w : Fin 2 → X} {B : ℝ} (hw : ‖w‖ ≤ B) :
    Equivalence.sq w ≤ 2*B^2 := by
  have h (i : Fin 2) : ‖w i‖^2 ≤ B^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w i).trans hw) 2
  rw [Equivalence.sq,Fin.sum_univ_two,two_mul]
  exact add_le_add (h 0) (h 1)

/-- A single top word pays the entire reciprocal spacing from its own
weight. The finite-dimensional constant is independent of the minimum. -/
theorem weighted_word {w : Q} {p J m r B : ℝ} {N n : ℕ}
    (hm : 0 < m) (hmin : m ≤ J) (hJ : J ≤ 1)
    (hr : 0 ≤ r) (htop : n = N → 1 ≤ r) (hw : ‖w‖ ≤ B) (hp : ‖p‖ ≤ B) :
    m^r * StripNorm.density N n J w p ≤ 10*B^2 := by
  have hpos := hm.trans_le hmin
  have hm₁ := hmin.trans hJ
  have hU := (norm_fst_le w).trans hw
  have hGeom := (norm_fst_le w.2).trans ((norm_snd_le w).trans hw)
  have hRes := (norm_snd_le w.2).trans ((norm_snd_le w).trans hw)
  have hD := (norm_fst_le w.2.1).trans hGeom
  have hK := (norm_snd_le w.2.1).trans hGeom
  have hV := (norm_fst_le w.2.2).trans hRes
  have hW := (norm_snd_le w.2.2).trans hRes
  have hbase : StripNorm.base w p ≤ 5*B^2 := by
    have hP := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have hS := pow_le_pow_left₀ (norm_nonneg _) hD 2
    rw [Real.norm_eq_abs,sq_abs] at hP hS
    unfold StripNorm.base
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hU 2,hP,hS,pair_sq hK]
  have hstate : StripNorm.state w ≤ 3*B^2 := by
    unfold StripNorm.state
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hV 2,pair_sq hW]
  have hplain : m^r*(StripNorm.base w p + J*StripNorm.state w) ≤ 8*B^2 := by
    have hw₁ : m^r ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hm hm₁ hr
    have hs := (mul_le_of_le_one_left (StripNorm.state_nonneg w) hJ).trans hstate
    refine (mul_le_of_le_one_left (add_nonneg (StripNorm.base_nonneg w p)
      (mul_nonneg hpos.le (StripNorm.state_nonneg w))) hw₁).trans ?_
    linarith only [hbase,hs]
  have hinv : m^r*(if n = N then Equivalence.sq w.2.1.2 / J else 0) ≤ 2*B^2 := by
    by_cases hn : n = N
    · have hsmall : m^r ≤ m := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hm hm₁ (htop hn)
      rw [if_pos hn,← mul_div_assoc,mul_comm (m^r),mul_div_assoc]
      exact (mul_le_of_le_one_right (Equivalence.sq_nonnegative _)
        ((div_le_one hpos).mpr (hsmall.trans hmin))).trans (pair_sq hK)
    · rw [if_neg hn,mul_zero]
      positivity
  rw [StripNorm.density,mul_add]
  linarith only [hplain,hinv]

private theorem scaled_le {ε : ℝ} (he : ε ∈ Ioc 0 1) (w : Q) :
    ‖SmallDensity.scaled ε w‖ ≤ ‖w‖ := by
  have h : ‖ε • w.2.1‖ ≤ ‖w.2.1‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he.1]
    exact mul_le_of_le_one_left (norm_nonneg _) he.2
  change max ‖w.1‖ (max ‖ε • w.2.1‖ ‖w.2.2‖) ≤
    max ‖w.1‖ (max ‖w.2.1‖ ‖w.2.2‖)
  exact max_le_max le_rfl (max_le_max h le_rfl)

/-- Data at one entrance point. Neither the spatial minimum nor a
bound for a current is part of these hypotheses. -/
structure Input (q : Chart) (F : Point → Point) (cut : ℝ → ℝ) (ν : ℝ)
    (N : ℕ) (ε M H B : ℝ) (x : Point) : Prop where
  test : ∃ (e : Eigen) (K : Set Q), q.e = e.scaled ε ∧
    StripNorm.UniformTest (symbols e) Top.form K M H ∧
    LowerMatrix.normalized ε (state q (F x)) ∈ K
  valid : ∀ᶠ y in 𝓝 x, q.Valid (F y)
  smooth : ContDiffAt ℝ ∞ (state q ∘ F) x
  spacing : q.J (F x) ≤ 1
  multiplier : let p := F x; let f := (PressureEnergy.Solution.graph q cut ν).fields
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2
  jets : ∀ α : Word, 0 < α.length → α.length ≤ N →
    ‖pulledStateJet q F α x‖ ≤ B ∧ ‖pulledPositionJet q F α x‖ ≤ B

/-- Exact specialization of the three currents to a zero-slope slice.
The representative of the column need only agree at the native point. -/
structure Rows (q : Chart) (F : Point → Point) (cut : ℝ → ℝ) (ν : ℝ)
    (low high aux : Word → Flux) (x : Point) (α : Word) (W : Point → Col) : Prop where
  column : W (F x) = StripNorm.column (pulledStateJet q F α x)
  lower : low α .t x = (PressureEnergy.Solution.graph q cut ν).current W .t (F x)
  upper : high α .t x = columnCurrent q W .t (F x)
  other : aux α .t x = ‖(pulledStateJet q F α x).1‖^2 + (pulledPositionJet q F α x)^2 +
    GeoFlux.flux (c q (F x)) (A q (F x)) (W (F x)) .t

variable {q : Chart} {F : Point → Point} {cut : ℝ → ℝ} {ν ε M H B m : ℝ} {N : ℕ}
  {x : Point} {α : Word} {low high aux : Word → Flux} {W : Point → Col}

def wordPrice (M H B : ℝ) := 15*testedCost M H*B^2

theorem Input.tested (u : Input q F cut ν N ε M H B x) (he : ε ∈ Ioc 0 1)
    (hN : 23 ≤ N) (ha : 0 < α.length) (hn : α.length ≤ N)
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) :
    m^(2*power α) * StripNorm.testedDensity N α.length (c q (F x)) (A q (F x)) 0
      (pulledStateJet q F α x) (pulledPositionJet q F α x) ≤ testedCost M H * (10*B^2) := by
  obtain ⟨e,K,heq,hTest,hK⟩ := u.test
  let w := pulledStateJet q F α x
  have hgauge (L : Q →L[ℝ] State) (h : ∀ᶠ y in 𝓝 x, q.e.ℓ (L (state q (F y))) = 0) :
      q.e.ℓ (L w) = 0 :=
    (jet_linear u.smooth (q.e.ℓ.comp L) α).symm.trans
      ((jet_congr (g := fun _ => (0:ℝ)) h α).self_of_nhds.trans (jet_zero α))
  have hV : (c q (F x)).ℓ w.2.2.1 = 0 := hgauge residual (u.valid.mono fun _ h => h.base.residual)
  have hW (i : Axis) : (c q (F x)).ℓ (w.2.2.2 i) = 0 := by
    have hy : PressureRows.label (dy i) = 0 := by
      change Cartesian.e (some i.succ) (some 0) = 0
      simp [Cartesian.e]
    exact hgauge (transverseState i)
      (u.valid.mono fun _ h => (h.gauge (dy i)).self_of_nhds.trans hy)
  have cmp := SmallDensity.test_packed_raw u.valid.self_of_nhds u.spacing he.1 heq
    hTest hK N α.length w (pulledPositionJet q F α x) hV hW
  have htop (ht : α.length = N) : 1 ≤ 2*power α := by
    have hlen : (23:ℝ) ≤ α.length := by exact_mod_cast hN.trans_eq ht.symm
    linarith only [hlen,degree_lo α,degree_weight α]
  obtain ⟨hw,hp⟩ := u.jets α ha hn
  refine (mul_le_mul_of_nonneg_left cmp.forward (Real.rpow_nonneg hm.le _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (weighted_word hm hmin u.spacing (mul_nonneg (by norm_num) (power_nonneg α)) htop
      ((scaled_le he _).trans hw) hp) (zero_le_one.trans cmp.one)

private theorem lower_bound (G : PressureEnergy.Graph) (p : Point) (V : Point → Col)
    (hu : G.fields.U p ∈ Ω) (hJ : 0 ≤ G.fields.J p)
    (hM : |G.fields.m p| * PressureEnergy.bound
      (G.fields.U p) (G.fields.K p) (G.fields.Λ p) ≤ 1/2) :
    0 ≤ G.current V .t p ∧ G.current V .t p ≤
      3/2 * (G.fields.J p * (G.fields.A p (G.Z V p) (G.Z V p) + G.squareY V p)) := by
  let f := G.fields
  let z := G.Z V p
  have hY : 0 ≤ G.squareY V p := by
    unfold PressureEnergy.Graph.squareY
    apply Finset.sum_nonneg
    intro i _
    exact ConeSpeed.metric_nonneg hu _
  have hZ : 0 ≤ f.A p z z := ConeSpeed.metric_nonneg hu _
  have hf : f.A p (f.test p z) z = f.A p z (f.test p z) := metric_comm _ _ _
  have htest : 1/2 * f.A p z z ≤ f.A p z (f.test p z) ∧
      f.A p z (f.test p z) ≤ 3/2 * f.A p z z := PressureEnergy.coercive hu hM z
  have heq : G.current V .t p = f.J p * (f.A p z (f.test p z) + G.squareY V p) := by
    change f.flux .t p z z + f.J p * G.squareY V p = _
    rw [f.flux_t,hf,mul_add]
  rw [heq,mul_left_comm (3/2 : ℝ)]
  constructor
  · exact mul_nonneg hJ (add_nonneg
      ((mul_nonneg (by norm_num) hZ).trans htest.1) hY)
  · apply mul_le_mul_of_nonneg_left _ hJ
    change f.A p z (f.test p z) + G.squareY V p ≤ 3/2 * (f.A p z z + G.squareY V p)
    linarith only [htest.2,hY]

/-- The multiplier can cost at most a factor of 3/2; the corrected
top and geometric currents are exactly their corresponding squares. -/
theorem Rows.comparison (r : Rows q F cut ν low high aux x α W)
    (u : Input q F cut ν N ε M H B x) :
    let principal := if α.length = N then high α .t x else low α .t x
    0 ≤ principal ∧ 0 ≤ aux α .t x ∧
      principal + aux α .t x ≤ 3/2 * StripNorm.testedDensity N α.length (c q (F x))
        (A q (F x)) 0 (pulledStateJet q F α x) (pulledPositionJet q F α x) := by
  let p := F x
  let G := PressureEnergy.Solution.graph q cut ν
  let w := pulledStateJet q F α x
  let d := pulledPositionJet q F α x
  let Z := (c q p).Z (W p)
  let C := Corrected.B (c q p) (W p)
  have hC : W p = StripNorm.column w := r.column
  have hv : q.Valid p := u.valid.self_of_nhds
  have hA : 0 ≤ aux α .t x := by
    rw [r.other]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (ConeSpeed.metric_nonneg hv.ambient _)
        (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg hv.ambient _))
  have hAux : aux α .t x = ‖w.1‖^2 + d^2 +
      GeoFlux.flux (c q p) (A q p) (W p) .t := r.other
  dsimp only
  by_cases ht : α.length = N
  · have hTop : high α .t x = q.J p *
        (A q p Z Z + ∑ i, A q p (C i) (C i)) := by
      rw [r.upper]
      simp only [columnCurrent, matrix, ColumnFlux.matrix_time, mul_add, Finset.mul_sum]
      rfl
    have hhi : 0 ≤ high α .t x := by
      rw [hTop]
      exact mul_nonneg hv.positive.le (add_nonneg (ConeSpeed.metric_nonneg hv.ambient _)
        (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg hv.ambient _))
    have heq : StripNorm.testedDensity N α.length (c q p) (A q p) 0 w d =
        aux α .t x + high α .t x := by
      rw [hAux,hTop]
      simp only [Z,C,hC,StripNorm.testedDensity,StripNorm.testedPair,
        StripNorm.transverseColumns,StripNorm.testVector,ht,if_true]
      rfl
    rw [if_pos ht]
    refine ⟨hhi,hA,?_⟩
    rw [heq]
    linarith only [hA,hhi]
  · let Y := G.fields.J p * (G.fields.A p (G.Z W p) (G.Z W p) + G.squareY W p)
    have hlo : 0 ≤ low α .t x ∧ low α .t x ≤ 3/2 * Y := by
      rw [r.lower]
      exact lower_bound G p W hv.ambient hv.positive.le u.multiplier
    have heq : StripNorm.testedDensity N α.length (c q p) (A q p) 0 w d =
        aux α .t x + Y := by
      rw [hAux]
      change _ = _ + (c q p).J * (A q p Z Z +
        ∑ i, A q p ((c q p).Y (W p) i) ((c q p).Y (W p) i))
      simp only [Z,hC,StripNorm.testedDensity,StripNorm.testedPair,
        StripNorm.transverseColumns,StripNorm.testVector,ht,if_false,zero_smul,sub_zero]
      rfl
    rw [if_neg ht]
    refine ⟨hlo.1,hA,?_⟩
    rw [heq]
    linarith only [hA,hlo.2]

theorem Rows.price (r : Rows q F cut ν low high aux x α W)
    (u : Input q F cut ν N ε M H B x) (he : ε ∈ Ioc 0 1)
    (hN : 23 ≤ N) (ha : 0 < α.length) (hn : α.length ≤ N)
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) :
    let principal := if α.length = N then high α .t x else low α .t x
    ‖m^(2*power α) * principal‖ ≤ wordPrice M H B ∧
    ‖m^(2*power α) * aux α .t x‖ ≤ wordPrice M H B := by
  intro principal
  obtain ⟨hp,ha',hc⟩ := r.comparison u
  have hw := Real.rpow_nonneg hm.le (2*power α)
  have both : m^(2*power α) * (principal + aux α .t x) ≤ wordPrice M H B := by
    refine (mul_le_mul_of_nonneg_left hc hw).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (u.tested he hN ha hn hm hmin)
      (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
    unfold wordPrice
    ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw hp),
    abs_of_nonneg (mul_nonneg hw ha')]
  exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha') hw).trans both,
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) hw).trans both⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.weighted_word
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Input.tested
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Rows.comparison
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Rows.price

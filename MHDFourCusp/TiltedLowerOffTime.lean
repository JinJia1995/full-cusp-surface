import MHDFourCusp.TiltedLowerNonJ
import MHDFourCusp.EntranceOffTimeSum
import MHDFourCusp.TiltedLowerAssembly
import MHDFourCusp.TiltedLowerSpatial

/-!
# Spatial derivatives of the tilted time column

A replaced time letter may cost three tenths in the weight. The
derivative of the spacing supplies a square root, the intercept uses
only geometry, and the slope keeps a full spacing. The three terms
are measured on the same lower current at every positive order.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff


private theorem lower_offtime_hit (q : Chart) (e : Eigen)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (i : Index) (N : ℕ) (m ε G H₁ K₁ : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)

    (hiα : i ∈ α) (hN : α.length ≤ N)
    (hr : (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g x))))
    (hG : |g x| ≤ G) (hH₁ : 0 ≤ H₁) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := fun j : Axis => t x * D (dy j) g x
    let θ : InterceptParam := (LowerMatrix.normalized ε (z x),g x,a)
    ‖slopeOp e θ‖ ≤ K₁ →
    |step i (q.J ∘ F) x| ≤ H₁ * Real.sqrt (q.J p) →
    let w := pulledStateJet q F (none :: α.erase i) x
    let E := g x • (-(α.count i : ℝ) • (step i (q.J ∘ F) x •
      frozenFineCLM (c q p) (actualTimeSlope q.e (z x) (g x) a w)))
    let c₁ := (symbols e).coeff θ.1
    let C := G * (α.count i : ℝ) * H₁ * ‖frozenFineCLM c₁‖ * K₁
    let S := pulledScaledSize q F ε N m x
    m ^ (power α + 3/10) * ‖E‖ ≤ C * S := by
  intro F p z a θ hK₁ hD w E c₁ C S
  let J := q.J p
  let β := none :: α.erase i
  have hβ : 0 < β.length := by simp [β]
  have hβN : β.length ≤ N := by
    simpa only [β,List.length_cons,(Recovery.removed hiα (show α.length = α.length from rfl)).1] using hN
  have hJ₀ : 0 ≤ J := hm.le.trans hmin
  have hG₀ := (abs_nonneg _).trans hG
  have hK₀ := (norm_nonneg (slopeOp e θ)).trans hK₁
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hεz : SmallFrozen.scaleQ ε θ.1 = z x := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
    rcases z x with ⟨v,k,b⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c q p = SmallFrozen.scaleCoeff ε c₁ := by
    have hh := SmallFrozen.coeff_scale he.ne' hr
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε θ.1) = _ at hh
    rw [hεz,← heq] at hh
    exact hh
  have hh := slope_test_covariance e c₁ θ ε he.ne' hr w
  rw [← hc,slopeOp_value] at hh
  have hh' : frozenFineCLM (c q p) (actualTimeSlope q.e (z x) (g x) a w) =
      frozenFineCLM c₁ (slopeOp e θ (inputUnits ε w)) := by
    change frozenFineCLM (c q p) (actualTimeSlope (e.scaled ε)
      (SmallFrozen.scaleQ ε θ.1) θ.2.1 θ.2.2 w) = _ at hh
    rw [hεz,← heq] at hh
    exact hh
  have heq' : E = g x • (-(α.count i : ℝ) • (step i (q.J ∘ F) x •
      frozenFineCLM c₁ (slopeOp e θ (inputUnits ε w)))) := by
    dsimp only [E]
    rw [hh']
  have hnorm : ‖E‖ ≤ C * (Real.sqrt J * ‖inputUnits ε w‖) := by
    rw [heq']
    simp only [norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (show 0 ≤ (α.count i : ℝ) from Nat.cast_nonneg _)]
    have hf := ((frozenFineCLM c₁).le_opNorm (slopeOp e θ (inputUnits ε w))).trans
      (mul_le_mul_of_nonneg_left ((slopeOp e θ).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _))) (norm_nonneg _))
    calc
      _ ≤ G * ((α.count i : ℝ) * ((H₁ * Real.sqrt J) *
          (‖frozenFineCLM c₁‖ * (K₁ * ‖inputUnits ε w‖)))) :=
        mul_le_mul hG (mul_le_mul_of_nonneg_left
          (mul_le_mul hD hf (norm_nonneg _) (mul_nonneg hH₁ (Real.sqrt_nonneg _)))
          (Nat.cast_nonneg _)) (by positivity) hG₀
      _ = _ := by dsimp [C]; ring
  have hw := (pulled_scaled_geometry_and_state q F ε x hm hJ₀ hJ hβ hβN).2
  have hInput : m ^ (power α + 3/10) * (Real.sqrt J * ‖inputUnits ε w‖) ≤ S :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inputUnits_norm ε he.le he₁ w) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hm.le _)).trans
      (weaken hm (hmin.trans hJ) (shift_le hiα none)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hw)
  have hpay : m ^ (power α + 3/10) * ‖E‖ ≤ C*S := calc
    _ ≤ m ^ (power α + 3/10) * (C * (Real.sqrt J * ‖inputUnits ε w‖)) :=
      mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hm.le _)
    _ = C * (m ^ (power α + 3/10) * (Real.sqrt J * ‖inputUnits ε w‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hInput hC
  exact hpay

theorem entrance_lower_offtime_work
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (i : Index) (N : ℕ) (m : ℝ)
    (cut : ℝ → ℝ) (ν : ℝ)
    {e : Eigen} {ε K₀ K₁ K₂ B H₁ G : ℝ}
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)

    (hiα : i ∈ α) (hN : α.length ≤ N)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hG : |g x| ≤ G) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let θ : Point → InterceptParam := fun y => (LowerMatrix.normalized ε (z y),g y,a y)
    PressureWord.Smooth q p → 0 ≤ H₁ →
    ‖slopeOp e (θ x)‖ ≤ K₀ →
    |step i (q.J ∘ F) x| ≤ H₁ * Real.sqrt (q.J p) →
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ K₁ →
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K₂ →
    ‖step i θ x‖ ≤ B →
    let R := PressureEnergy.Solution.graph q cut ν
    let f := R.fields
    let Y := entranceWordColumn q t d₀ g α
    let L := Ring.inverse (f.lowerClockMatrix p (a x))
    let N₀ := f.lowerClockMatrix p (a x) - f.m p • f.M p
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a x i| ≤ 1/4) →
    (∀ i : Axis, |R.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    let w := pulledStateJet q F (none :: α.erase i) x
    let E := g x • (-(α.count i : ℝ) • frozenFineCLM (c q p)
      (fine (step i (entrancePressureOperator q t d₀ g) x (Pi.single none w))))
    let T := G * (α.count i : ℝ) * ‖frozenFineCLM ((symbols e).coeff (θ x).1)‖
    let S := pulledScaledSize q F ε N m x
    let D₀ := (8/3:ℝ)*Real.sqrt ‖f.A p‖ *
      (m ^ power α * Real.sqrt ((17/9:ℝ) * affineLowerCurrent R Y t d₀ g .t x))
    m ^ (2*power α) * |2 * f.A p (N₀ (R.Z Y p)) (L E.1)| ≤
      m ^ (-(4/5 : ℝ)) * (D₀*((T*H₁*K₀ + T*K₂*B)*S)) +
        m ^ (-(3/10 : ℝ)) * (D₀*(T*K₁*B*S)) := by
  intro F p z a θ hs hH₁ hK₀ hJd hK₁ hK₂ hB R f Y L N₀ hspd ha₀ hd hmul w E T S D₀
  let b := q.J p
  let X := frozenFineCLM (c q p)
  let J := q.J ∘ F
  let C := fun y => actualTimeSlope q.e (z y) (g y) (a y) w
  let I := fun y => actualTimeFine q.e (atSpacing (z y) 0) (g y) (a y) w
  let e0 := g x • (-(α.count i : ℝ) • step i J x • X (C x))
  let e1 := g x • (-(α.count i : ℝ) • X (step i C x))
  let e2 := g x • (-(α.count i : ℝ) • X (step i I x))
  let W := fun U : TestBlock => 2 * f.A p (N₀ (R.Z Y p)) (L U.1)
  let mα := m ^ (2*power α)
  have hmα : 0 ≤ mα := Real.rpow_nonneg hm.le _
  have hb : 0 ≤ b := (hm.trans_le hmin).le
  have hJg : (fun y => (z y).2.1.1) = J := rfl
  have hE : E = e0 + b • e1 + e2 := by
    unfold E e0 e1 e2
    rw [entrance_fine_time_direction_split q t d₀ g x i w hs hq hg hi.self_of_nhds.1 ha]
    change g x • (-(α.count i : ℝ) • X (step i J x • C x + b • step i C x + step i I x)) = _
    simp only [map_add, map_smul, smul_add, smul_smul]
    congr 2
    ring
  have hW : W E = W e0 + b * W e1 + W e2 := by
    rw [hE]
    simp only [W, Prod.fst_add, Prod.smul_fst, map_add, map_smul, smul_eq_mul]
    ring
  let r := Real.sqrt ((17/9:ℝ) * affineLowerCurrent R Y t d₀ g .t x)
  let C := (8/3:ℝ) * Real.sqrt ‖f.A p‖
  let Z := C * r / Real.sqrt b
  have hb' := Real.sqrt_pos.mpr (hm.trans_le hmin)
  have hZ : 0 ≤ Z := by unfold Z C r; positivity
  have hU : 0 ≤ D₀ := by unfold D₀; positivity
  have ht : m ^ power α * (Real.sqrt b * Z) ≤ D₀ := by
    unfold Z
    rw [mul_comm (Real.sqrt b), div_mul_cancel₀ _ hb'.ne']
    exact le_of_eq (by unfold C r D₀; ring)
  have hWZ (v : TestBlock) : |W v| ≤ Z * ‖v‖ := by
    have h₁ := lower_nonJ_test_from_time_mass R Y t d₀ g x v.1
      hv.self_of_nhds.ambient hspd ha₀ hd hmul (hm.trans_le hmin)
    change Real.sqrt b * |W v| ≤ C*r*‖v.1‖ at h₁
    apply le_of_mul_le_mul_left _ hb'
    rw [← mul_assoc, show Real.sqrt (q.J (affineClock t d₀ g x)) * Z = C*r by
      unfold Z; rw [mul_comm,div_mul_cancel₀ _ hb'.ne']]
    exact h₁.trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (by unfold C r; positivity))
  have hit := lower_offtime_hit q e t d₀ g x α i N m ε G H₁ K₀ hm hmin hJ he he₁ heq
    hiα hN hr.self_of_nhds hG hH₁ hK₀ hJd
  have p0 : m ^ (power α - (-(3/10 : ℝ))) * ‖e0‖ ≤ T*H₁*K₀*S := by
    rw [sub_neg_eq_add]
    convert hit using 1
    dsimp only [T]
    ring
  have p1 := entrance_offtime_slope_pair_paid q e t d₀ g x α i N m ε G K₁ B D₀ Z
    hm hmin hJ he he₁ hN hiα heq hq hg hi.self_of_nhds.1 ha hr hG hZ hU ht hK₁ hB
  have p2 := entrance_offtime_intercept_pair_paid q e t d₀ g x α i N m ε G K₂ B D₀ Z
    hm hmin hJ he he₁ hN hiα heq hq hg hi.self_of_nhds.1 ha hr hG hZ hU ht hK₂ hB
  have p0' : mα * |W e0| ≤ m ^ (-(4/5 : ℝ)) * (D₀*(T*H₁*K₀*S)) := by
    apply (mul_le_mul_of_nonneg_left (hWZ e0) hmα).trans
    simpa only [show -(3/10 : ℝ)-1/2 = -(4/5 : ℝ) by norm_num] using
      weak_strong_pair_shift hm hmin hZ (norm_nonneg e0) hU ht p0
  have p1' : mα * (b * |W e1|) ≤ m ^ (-(3/10 : ℝ)) * (D₀*(T*K₁*B*S)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hWZ e1) hb) hmα).trans p1
  have p2' : mα * |W e2| ≤ m ^ (-(4/5 : ℝ)) * (D₀*(T*K₂*B*S)) :=
    (mul_le_mul_of_nonneg_left (hWZ e2) hmα).trans p2
  change mα * |W E| ≤ _
  rw [hW]
  calc
    _ ≤ mα * (|W e0| + b * |W e1| + |W e2|) := by
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right
        ((abs_add_le _ _).trans_eq ?_) _)) hmα
      rw [abs_mul b (W e1),abs_of_nonneg hb]
    _ = mα*|W e0| + mα*(b*|W e1|) + mα*|W e2| := by ring
    _ ≤ _ := (add_le_add (add_le_add p0' p1') p2').trans_eq (by ring)

/-- The tested source splits before taking absolute values. The first
input contains the full noncentral row. The other input is the signed
spatial row. Multiplicity is already included in each vector. -/
private theorem lower_offtime_sum_bound
    (α : Word) (u g : ℝ) (A : State →L[ℝ] ℝ)
    (b : TimeCoeff) (r s sp : Rows) (V : Index → TestBlock) (cost : Index → ℝ)
    (hu : 0 ≤ u) (hs : s = -sp)
    (he : g • frozenFineCLM b (fine (sp - r)) =
      ∑ i ∈ Finset.univ.erase (none : Index), V i)
    (hz : ∀ i, i ∉ α → V i = 0)
    (hp : ∀ i ∈ α, i ≠ none → u * |A (V i).1| ≤ cost i) :
    u * |-A (lowerNonJFineMap b (g • r)) - A (lowerNonJFineMap b (g • s))| ≤
      ∑ i ∈ (Finset.univ.erase (none : Index)).filter (fun i => i ∈ α), cost i := by
  let I := (Finset.univ.erase (none : Index)).filter (fun i => i ∈ α)
  let L := A.comp (ContinuousLinearMap.fst ℝ State PressureRows.Bundle)
  have hsum : g • frozenFineCLM b (fine (sp - r)) = ∑ i ∈ I, V i := by
    rw [he]
    symm
    exact Finset.sum_filter_of_ne (fun i _ hne => by
      by_contra h
      exact hne (hz i h))
  have hw : -A (lowerNonJFineMap b (g • r)) - A (lowerNonJFineMap b (g • s)) =
      L (g • frozenFineCLM b (fine (sp - r))) := by
    rw [hs]
    simp only [L, lowerNonJFineMap, ContinuousLinearMap.comp_apply, map_smul,
      map_neg, map_sub, smul_eq_mul]
    ring
  rw [hw, hsum, map_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hu).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
  exact hp i h₂ (Finset.mem_erase.mp h₁).1

/-- Remove the spatial contribution from the same tested row used
in the lower divergence. Only derivatives along spatial letters in
the word need the square-root bound for the pulled spacing. The
time derivative of the spacing does not enter that hypothesis. -/
theorem entrance_lower_offtime_sum
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    (cut : ℝ → ℝ) (ν : ℝ)
    {e : Eigen} {ε K₀ K₁ K₂ B H₁ G : ℝ}
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hN : α.length ≤ N)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ j : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hG : |g x| ≤ G) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := lowerClockSlope t g
    let θ : Point → InterceptParam := fun y => (LowerMatrix.normalized ε (z y),g y,a y)
    PressureWord.Smooth q p → 0 ≤ H₁ →
    ‖slopeOp e (θ x)‖ ≤ K₀ →
    (∀ i ∈ α, i ≠ none → |step i (q.J ∘ F) x| ≤ H₁ * Real.sqrt (q.J p)) →
    ‖fderiv ℝ (slopeOp e) (θ x)‖ ≤ K₁ →
    ‖fderiv ℝ (interceptOp e) (θ x)‖ ≤ K₂ →
    (∀ i ∈ α, i ≠ none → ‖step i θ x‖ ≤ B) →
    let R := PressureEnergy.Solution.graph q cut ν
    let f := R.fields
    let Y := entranceWordColumn q t d₀ g α
    (∀ j : Axis, PressureEnergy.axis (f.U p) j.succ ≤ 7/4) →
    (∑ j, |a x j| ≤ 1/4) →
    (∀ j : Axis, |R.d j p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    let P := entrancePressureOperator q t d₀ g
    let out := lowerNonJFineMap (c q p)
    let work := lowerWork R Y p (a x)
    let T := fun i : Index => G * (α.count i : ℝ) * ‖frozenFineCLM ((symbols e).coeff (θ x).1)‖
    let S := pulledScaledSize q F ε N m x
    let D₀ := (8/3:ℝ)*Real.sqrt ‖f.A p‖ *
      (m ^ power α * Real.sqrt ((17/9:ℝ) * affineLowerCurrent R Y t d₀ g .t x))
    m ^ (2*power α) * |-work (out (g x • clockOther α P z x)) -
      work (out (g x • lowerSpatialRows q F x α))| ≤
      ∑ i ∈ (Finset.univ.erase (none : Index)).filter (fun i => i ∈ α),
        (m ^ (-(4/5 : ℝ)) * (D₀*((T i*H₁*K₀ + T i*K₂*B)*S)) +
          m ^ (-(3/10 : ℝ)) * (D₀*(T i*K₁*B*S))) := by
  intro F p z a θ hs hH₁ hK₀ hJd hK₁ hK₂ hB R f Y hspd ha₀ hd hmul P out work T S D₀
  let O := operator q.e ∘ z
  let W := fun i : Index => jet (α.erase i) (gradient z) x
  let sp := α.count none • step none O x (spatialMask (W none)) +
    ∑ i ∈ Finset.univ.erase (none : Index), α.count i • step i O x (spatialMask (W i))
  let V := fun i : Index => g x • (-(α.count i : ℝ) •
    frozenFineCLM (c q p) (fine (step i P x (Pi.single none
      (pulledStateJet q F (none :: α.erase i) x)))))
  let cost := fun i : Index =>
    m ^ (-(4/5 : ℝ)) * (D₀*((T i*H₁*K₀ + T i*K₂*B)*S)) +
      m ^ (-(3/10 : ℝ)) * (D₀*(T i*K₁*B*S))
  have hsp : lowerSpatialRows q F x α = -sp := by
    unfold lowerSpatialRows
    dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (none : Index))]
  have hsum : g x • frozenFineCLM (c q p) (fine (sp - clockOther α P z x)) =
      ∑ i ∈ Finset.univ.erase (none : Index), V i :=
    entrance_clock_other_fine_current q t d₀ g x α hs hq hg hi.self_of_nhds.1 ha
  refine lower_offtime_sum_bound α _ _ work (c q p) (clockOther α P z x)
    (lowerSpatialRows q F x α) sp V cost (Real.rpow_nonneg hm.le _) hsp hsum ?_ ?_
  · intro i hiα
    simp [V,List.count_eq_zero_of_not_mem hiα]
  · intro i hiα hin
    exact entrance_lower_offtime_work q t d₀ g x α i N m cut ν hm hmin hJ he he₁ heq
      hiα hN hv hi hq hg ha hr hG hs hH₁ hK₀ (hJd i hiα hin) hK₁ hK₂ (hB i hiα hin)
      hspd ha₀ hd hmul

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_offtime_sum

import MHDFourCusp.TiltedMaterialStep

/-!
# Work in the transverse columns

We use the actual equation for U. The only derivative of a word left in
the error is the projected, curl-corrected row. It carries both the lapse
and the full square root of the spacing. The neighbor loss occurs once
and only in the coefficient of the squared state size.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

def workCost (A P B K : ℝ) : ℝ :=
  A * uCost P * rCost P B + (2*B + B*(P+4))*K*stepCost A P

def loadCost (A P : ℝ) : ℝ := 2 * A * uCost P

theorem neighbor_bound (q : Chart) (G : Graph) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) (j : Index)
    {P A S m r : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1) (hr : 0 ≤ r) :
    let F := affineClock t d₀ g
    let p := F x
    let v := G.Z (entranceWordColumn q t d₀ g (j::α)) p
    let z := D (Cartesian.e j) (lowerPackedZMap G ∘ F) x (jet α (state q ∘ F) x)
    let u := m ^ power α
    let b := m ^ power (j::α)
    0 ≤ G.fields.J p → ‖G.fields.A p‖ ≤ A →
    u*r ≤ Real.sqrt A * uCost P * S →
    weightedNorm (G.fields.J p) b v ≤ zCost P * S →
    weightedNorm (G.fields.J p) u z ≤ 2 * tCost P * S →
    neighborCost q G t d₀ g x α m r j ≤ spatialLoss m * (stepCost A P * S^2) := by
  intro F p v z u b hj hA hU hv hz
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos hm _).le
  have hb : 0 ≤ b := (Real.rpow_pos_of_pos hm _).le
  have hV : b * lengthJ G p v ≤ Real.sqrt A * zCost P * S :=
    (lengthJ_norm G p v hj hb hA).trans ((mul_le_mul_of_nonneg_left hv
      (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hT : u * lengthJ G p z ≤ Real.sqrt A * (2 * tCost P) * S :=
    (lengthJ_norm G p z hj hu hA).trans ((mul_le_mul_of_nonneg_left hz
      (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  exact work_step (mul_nonneg hu hr) (mul_nonneg hb (Real.sqrt_nonneg _))
    (mul_nonneg hu (Real.sqrt_nonneg _)) hU hV hT (spatialLoss_one hm hm₁)

theorem remainder_work (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (i : Axis)
    {A P B S s u μ : ℝ} (hu : 0 ≤ u) (hμ : 1 ≤ μ)
    (hP : 0 ≤ P) (hB : 0 ≤ B) :
    let p := affineClock t d₀ g x
    let Y := U G W t d₀ g i x
    let r := lengthJ G p Y
    let R := remainder G W t d₀ g i x
    let E := transverseLoad G W p (g x) u i
    0 ≤ G.fields.J p → ‖G.fields.A p‖ ≤ A →
    u * (Real.sqrt (G.fields.J p) * s) ≤ S →
    u * r ≤ Real.sqrt A * uCost P * S →
    ‖R‖ ≤ rCost P B * s + 2 * (|g x| * ‖transverseError G W p i‖) →
    u^2 * (r * lengthJ G p R) ≤
      μ * (A * uCost P * rCost P B * S^2) + loadCost A P * S * E := by
  intro p Y r R E hj hA hs hU hR
  have hA₀ := (norm_nonneg (G.fields.A p)).trans hA
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 0 ≤ rCost P B := by
    unfold rCost pCost tCost vCost zCost yCost
    positivity
  have hY : 0 ≤ uCost P := by
    unfold uCost pCost zCost yCost
    positivity
  have hRn : weightedNorm (G.fields.J p) u R ≤ rCost P B * S + 2 * E := by
    calc
      _ ≤ u * (Real.sqrt (G.fields.J p) * (rCost P B * s +
          2 * (|g x| * ‖transverseError G W p i‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)) hu
      _ = rCost P B * (u * (Real.sqrt (G.fields.J p) * s)) + 2 * E := by
        unfold E transverseLoad weightedNorm
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hs hr) le_rfl
  have hR' := (lengthJ_norm G p R hj hu hA).trans
    (mul_le_mul_of_nonneg_left hRn (Real.sqrt_nonneg _))
  have htest := mul_le_mul hU hR' (mul_nonneg hu (Real.sqrt_nonneg _))
    ((mul_nonneg hu hr₀).trans hU)
  calc
    _ = u * r * (u * lengthJ G p R) := by ring
    _ ≤ _ := htest
    _ = A * uCost P * rCost P B * S^2 + loadCost A P * S * E := by
      unfold loadCost
      linear_combination (uCost P * S * (rCost P B * S + 2 * E)) * Real.sq_sqrt hA₀
    _ ≤ _ := add_le_add (le_mul_of_one_le_left (by positivity) hμ) le_rfl

private theorem scalar_product {a b c d : ℝ} (h : b ≤ d) (k : a ≤ c)
    (ha : 0 ≤ a) (hd : 0 ≤ d) : a*b ≤ c*d :=
  (mul_le_mul_of_nonneg_left h ha).trans (mul_le_mul_of_nonneg_right k hd)

theorem neighbor_work {c : Coeff} {a : Axis → ℝ} {g H₀ P B : ℝ} {H : Index → ℝ}
    (hd : ∀ i, |c.d i| ≤ (7/4 : ℝ)) (ha : ∑ i, |a i| ≤ (1/4 : ℝ))
    (hg : |g| ≤ B) (hσ : |c.σ| ≤ P)
    (hH₀ : 0 ≤ H₀) (hH : ∀ j, Spatial j → H j ≤ H₀) (i : Axis) :
    |rho c a * g| * H (sideIndex i) +
      |a i * g| * (|c.σ| * H normalIndex + ∑ j, |c.d j| * H (sideIndex j)) ≤
      (2*B + B*(P+4)) * H₀ := by
  have hP := (abs_nonneg _).trans hσ
  have h₁ : |rho c a * g| ≤ 2*B := by
    rw [abs_mul]
    exact mul_le_mul (rho_small hd ha) hg (abs_nonneg _) (by norm_num)
  have h₂ : |a i * g| ≤ B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (axis_small ha i)).trans hg
  have hside (j : Axis) : |c.d j| * H (sideIndex j) ≤ 2 * H₀ :=
    scalar_product (hH _ (Or.inr ⟨j,rfl⟩)) ((hd j).trans (by norm_num)) (abs_nonneg _) hH₀
  have h₃ : |c.σ| * H normalIndex + (∑ j, |c.d j| * H (sideIndex j)) ≤ (P+4)*H₀ := by
    refine (add_le_add (scalar_product (hH _ (Or.inl rfl)) hσ (abs_nonneg _) hH₀)
      (axis_two hside)).trans_eq ?_
    ring
  rw [add_mul, mul_assoc B]
  exact add_le_add (scalar_product (hH _ (Or.inr ⟨i,rfl⟩)) h₁ (abs_nonneg _) hH₀)
    (scalar_product h₃ h₂ (abs_nonneg _) (by positivity))

/-- All tests below are on the very same cut. The two derivative
hypotheses on the packed state and on the inverse clock are local
hypotheses needed by the native transport identity. -/
structure TransportData (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (m ε P A B K : ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1
  weight : 0 < m
  spacing : m ≤ q.J (affineClock t d₀ g x)
  upper : q.J (affineClock t d₀ g x) ≤ 1
  tm : t dt = 1
  nm : t db = 0
  tr : ∀ i : Axis, t (dy i) = 0
  diff : ContDiffAt ℝ 2 g x
  time : D dt g x = 0
  normal : D db g x = 0
  inv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y
  cont : ContinuousAt g (clockChange t dt g x)
  valid : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y)
  smooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) y
  coeff : SmallChange.Bounds q (affineClock t d₀ g x) ε P
  drift : ∀ i, |(c q (affineClock t d₀ g x)).d i| ≤ (7/4 : ℝ)
  slope : ∑ i, |lowerClockSlope t g x i| ≤ (1/4 : ℝ)
  metric : ‖(base q).fields.A (affineClock t d₀ g x)‖ ≤ A
  bound : CutBounds (PressureEnergy.Solution.graph q cut ν) t d₀ g x B
  frame : (PressureEnergy.Solution.graph q cut ν).FrameC1 (affineClock t d₀ g x)
  proj₀ : 0 ≤ K
  proj : ∀ v, PressureEnergy.size (q.U (affineClock t d₀ g x))
    ((c q (affineClock t d₀ g x)).P v) ≤ K * PressureEnergy.size (q.U (affineClock t d₀ g x)) v

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m ε P A B K : ℝ}

theorem TransportData.U_bound (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length ≤ N) (i : Axis) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let S := pulledScaledSize q F ε N m x
    weightedNorm (q.J p) (m ^ power α) (U G W t d₀ g i x) ≤ uCost P * S := by
  intro G F p W S
  obtain ⟨hw,hs,_⟩ := entrance_column q t d₀ g cut ν x α N d.positive.le d.small d.weight
    d.tm d.inv d.coeff hα hN (d.weight.le.trans d.spacing) d.upper
  have hP : 0 ≤ P := zero_le_one.trans d.coeff.one
  have hu : 0 ≤ uCost P := by unfold uCost pCost zCost yCost; positivity
  exact weightedNorm_bound (Real.rpow_pos_of_pos d.weight _).le hu hs
    (U_norm q t d₀ g cut ν x W i d.positive d.coeff d.drift d.slope hw)

/-- Weight the transported equation before summing the direction
index. The exposure of the genuine row is linear in its norm. -/
theorem TransportData.U_work (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length < N) (i : Axis) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g α
    let S := pulledScaledSize q F ε N m x
    let a := lowerClockSlope t g x
    let L := direction (G.c p) a (g x)
    let Y := U G W t d₀ g i
    let u := m ^ power α
    Graph.ColumnC1 W p →
    u^2 * |G.fields.J p * G.fields.A p (Y x) (D L Y x)| ≤
      spatialLoss m * (workCost A P B K * S^2) +
        loadCost A P * S * transverseLoad G W p (g x) u i := by
  intro G F p W S a L Y u hW
  let r := lengthJ G p (Y x)
  let H := fun j => K * neighborCost q G t d₀ g x α m r j
  let H₀ := K * (spatialLoss m * (stepCost A P * S^2))
  have hj : 0 ≤ q.J p := d.weight.le.trans d.spacing
  have hm := d.spacing.trans d.upper
  have hP : 0 ≤ P := zero_le_one.trans d.coeff.one
  have hK := d.proj₀
  have hμ := spatialLoss_one d.weight hm
  have hμ₀ := zero_le_one.trans hμ
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos d.weight _).le
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hU : u * r ≤ Real.sqrt A * uCost P * S :=
    (lengthJ_norm G p (Y x) hj hu d.metric).trans
      ((mul_le_mul_of_nonneg_left (d.U_bound α N hα hN.le i)
        (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hH : ∀ j, Spatial j → H j ≤ H₀ := by
    intro j hsp
    obtain ⟨hv,hz⟩ := entrance_spatial_pair q t d₀ g cut ν x α N j hsp d.positive.le
      d.small d.weight d.tm d.nm d.tr (d.diff.differentiableAt (by decide)) d.normal
      d.inv d.coeff hα hN hj d.upper d.frame d.slope
    exact mul_le_mul_of_nonneg_left
      (neighbor_bound q G t d₀ g x α j d.weight hm hr hj d.metric hU hv hz) hK
  have hH₀ : 0 ≤ H₀ := by
    unfold H₀ stepCost uCost pCost zCost tCost yCost
    positivity
  have hN' := neighbor_work (c := G.c p) d.drift d.slope d.bound.lapse
    (sigma_le d.small d.coeff) hH₀ hH i
  obtain ⟨hw,hs,_⟩ := entrance_column q t d₀ g cut ν x α N d.positive.le d.small d.weight
    d.tm d.inv d.coeff hα hN.le hj d.upper
  have hR := remainder_work G W t d₀ g x i hu hμ hP d.bound.nonneg hj d.metric hs hU
    (remainder_norm q t d₀ g cut ν x W i d.positive d.small d.coeff
      d.drift d.slope hw d.bound)
  have hwork := weighted_work q cut ν t d₀ g x α i d.tm d.nm d.tr d.diff d.time d.normal
    d.inv d.cont d.valid d.smooth d.weight hm hK d.frame hW d.proj
  refine hwork.trans ?_
  rw [add_assoc]
  refine (add_le_add hR hN').trans_eq ?_
  unfold workCost H₀
  ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end

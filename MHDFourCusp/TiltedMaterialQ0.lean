import MHDFourCusp.TiltedMaterialBackground
import MHDFourCusp.TiltedCurlPaidTest

/-!
# The projected rows in the Z background

The same two physical transverse errors occur in the U equations and in
Q₀. We expose them before estimating the pairing. The coefficient changes
act on the old column, so their common contribution has a factor ε.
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

def qInput (G : Graph) (W : Point → Col) (p : Point) : State :=
  let c := G.c p
  c.Q₀ (lowerCurlRows c (Graph.diff W p)) (W p) (G.change p)

def qWork (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ) (s : ℝ) : ℝ :=
  s * (G.fields.J p * lowerWork G W p a (qInput G W p))

def qInputCost (P : ℝ) := (1+3*P) * tCost P
def qWorkCost (A P B : ℝ) := 8 * A * zCost P * B * qInputCost P
def qLoadCost (A P : ℝ) := 8 * A * zCost P * P

theorem qInput_norm (G : Graph) (W : Point → Col) (p : Point)
    {P ε s : ℝ} (h : ColumnBounds G p (W p) P ε s)
    (hC : ∀ i, ‖(G.c p).C i‖ ≤ P) (hD : ∀ i, ‖(G.c p).D i‖ ≤ P)
    (hσ : |(G.c p).σ| ≤ P) :
    ‖qInput G W p‖ ≤ P * (∑ i, ‖transverseError G W p i‖) + qInputCost P * ε * s := by
  let c₀ := G.c p
  let T := fun j => c₀.T (W p) (G.change p j)
  let e := transverseError G W p
  have h₁ : ‖∑ i, c₀.C i (e i)‖ ≤ P * ∑ i, ‖e i‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => apply_le (hC i) (le_refl ‖e i‖))
  have h₂ : ‖∑ i, c₀.D i (T (.y i))‖ ≤ 2 * (P * (tCost P * ε * s)) :=
    (norm_sum_le _ _).trans (axis_two fun i => apply_le (hD i) (h.T (.y i)))
  change ‖(∑ i, c₀.C i (e i)) + T .t + c₀.σ • T .a + (∑ i, c₀.D i (T (.y i)))‖ ≤
    P * (∑ i, ‖e i‖) + qInputCost P * ε * s
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ (h.T .t)))
      (scalar_le hσ (h.T .a)))) h₂).trans_eq ?_)
  unfold qInputCost
  ring

theorem qInput_weighted (G : Graph) (W : Point → Col) (p : Point)
    {P ε s w b B S : ℝ} (hw : 0 ≤ w) (hb : |b| ≤ B) (he : 0 ≤ ε)
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hs : w * (Real.sqrt (G.fields.J p) * s) ≤ S)
    (hQ : ‖qInput G W p‖ ≤
      P * (∑ i, ‖transverseError G W p i‖) + qInputCost P * ε * s) :
    |b| * weightedNorm (G.fields.J p) w (qInput G W p) ≤
      P * totalLoad G W p b w + B * qInputCost P * ε * S := by
  have hk : 0 ≤ qInputCost P := by unfold qInputCost tCost yCost; positivity
  let J := G.fields.J p
  calc
    _ ≤ |b| * (w * (Real.sqrt J * (P * (∑ i, ‖transverseError G W p i‖) +
          qInputCost P * ε * s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hQ (Real.sqrt_nonneg _)) hw) (abs_nonneg _)
    _ = P * totalLoad G W p b w +
        |b| * (qInputCost P * ε * (w * (Real.sqrt J * s))) := by
      simp only [totalLoad, transverseLoad, weightedNorm, ← Finset.mul_sum, J]
      ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      simp only [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hs he) hk) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hb (by positivity))

variable {q : Chart} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {cut : ℝ → ℝ} {ν : ℝ} {x : Point} {m ε P A B K : ℝ}

theorem TransportData.qWork_bound (d : TransportData q t d₀ g cut ν x m ε P A B K)
    (α : Word) (N : ℕ) (hα : 0 < α.length) (hN : α.length ≤ N) :
    let G := PressureEnergy.Solution.graph q cut ν
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let W := entranceWordColumn q t d₀ g α
    let a := lowerClockSlope t g x
    let u := m ^ power α
    let S := pulledScaledSize q F ε N m x
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    u^2 * |qWork G W p a (g x)| ≤ qWorkCost A P B * ε * S^2 +
      qLoadCost A P * S * totalLoad G W p (g x) u := by
  intro G F p f W a u S hs hm
  let E := qInput G W p
  let Z := G.Z W p
  let J := f.J p
  have hJ : 0 ≤ J := d.weight.le.trans d.spacing
  have hP := zero_le_one.trans d.coeff.one
  have hA : ‖f.A p‖ ≤ A := d.metric
  have hA₀ := (norm_nonneg (f.A p)).trans hA
  have hu : 0 ≤ u := (Real.rpow_pos_of_pos d.weight _).le
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hZ₀ : 0 ≤ zCost P := by unfold zCost yCost; positivity
  obtain ⟨hw,hz,hZ⟩ := entrance_column q t d₀ g cut ν x α N d.positive.le d.small d.weight
    d.tm d.inv d.coeff hα hN hJ d.upper
  have hQ := qInput_weighted G W p hu d.bound.lapse d.positive.le hP hS hz
    (qInput_norm G W p hw d.coeff.C d.coeff.D (sigma_le d.small d.coeff))
  have hW : |lowerWork G W p a E| ≤ 8 * A * ‖Z‖ * ‖E‖ :=
    (lowerWork_norm G W p a E d.frame.state hs d.slope hm).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by norm_num)) (norm_nonneg _)) (norm_nonneg _))
  change u^2 * |g x * (J * lowerWork G W p a E)| ≤ _
  rw [abs_mul, abs_mul J, abs_of_nonneg hJ]
  calc
    _ ≤ u^2 * (|g x| * (J * (8 * A * ‖Z‖ * ‖E‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hW hJ) (abs_nonneg _)) (sq_nonneg _)
    _ = 8 * A * weightedNorm J u Z * (|g x| * weightedNorm J u E) := by
      unfold weightedNorm
      linear_combination -8 * A * u^2 * |g x| * ‖Z‖ * ‖E‖ * Real.sq_sqrt hJ
    _ ≤ 8 * A * (zCost P * S) * (P * totalLoad G W p (g x) u + B * qInputCost P * ε * S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hZ (by positivity)) hQ
        (mul_nonneg (abs_nonneg _) (weightedNorm_nonneg hu _)) (by positivity)
    _ = _ := by unfold qWorkCost qLoadCost; ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end

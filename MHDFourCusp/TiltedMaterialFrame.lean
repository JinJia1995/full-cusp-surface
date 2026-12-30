import MHDFourCusp.TiltedMaterialColumns

/-!
# Terms in the material equation with no derivative of the word

The genuine error in the transverse row occurs multiplied by the
outer lapse. We keep this factor so the divided clock in the native
row never requires a separate bound for the reciprocal lapse here.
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

/-- First derivatives of the fixed coefficients along the material
direction. The spacing gradient is taken on the cut. -/
structure CutBounds (G : Graph) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (B : ℝ) : Prop where
  lapse : |g x| ≤ B
  rate' : |D (direction (G.c (affineClock t d₀ g x)) (lowerClockSlope t g x) (g x))
      (rate G t d₀ g) x| ≤ B
  projection' : ∀ i, ‖D (direction (G.c (affineClock t d₀ g x)) (lowerClockSlope t g x) (g x))
      (tiltP G t d₀ g i) x‖ ≤ B
  metric' : ‖D (direction (G.c (affineClock t d₀ g x)) (lowerClockSlope t g x) (g x))
      (G.fields.A ∘ affineClock t d₀ g) x‖ ≤ B
  drift' : ∀ i, |partialD (.y i) (G.d i) (affineClock t d₀ g x)| ≤ B
  normal : |D db (G.fields.J ∘ affineClock t d₀ g) x| ≤
    B * Real.sqrt (G.fields.J (affineClock t d₀ g x))
  side : ∀ i, |D (dy i) (G.fields.J ∘ affineClock t d₀ g) x| ≤
    B * Real.sqrt (G.fields.J (affineClock t d₀ g x))

theorem CutBounds.nonneg {G : Graph} {t : Point →L[ℝ] ℝ} {d₀ : Point} {g : Point → ℝ}
    {x : Point} {B : ℝ} (h : CutBounds G t d₀ g x B) : 0 ≤ B :=
  (abs_nonneg _).trans h.lapse

theorem sigma_le {q : Chart} {p : Point} {ε P : ℝ} (he₁ : ε ≤ 1)
    (h : SmallChange.Bounds q p ε P) : |(c q p).σ| ≤ P :=
  h.sigma.trans (mul_le_of_le_one_right (zero_le_one.trans h.one) he₁)

theorem along_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Coeff} {P s : ℝ} (hσ : |c.σ| ≤ P) (hd : ∀ i, |c.d i| ≤ (7/4 : ℝ))
    {w : PressureEnergy.Dir → E} (hw : ∀ j, ‖w j‖ ≤ s) :
    ‖c.D₀ w‖ ≤ s + P * s + 2 * (2 * s) := by
  unfold Column.Coeff.D₀ Column.Coeff.along
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans
    (add_le_add (hw .t) (scalar_le hσ (hw .a)))) ?_
  exact (norm_sum_le _ _).trans (axis_two fun i =>
    scalar_le ((hd i).trans (by norm_num)) (hw (.y i)))

theorem change_velocity {q : Chart} {p : Point} {ε P : ℝ}
    (he₁ : ε ≤ 1) (h : SmallChange.Bounds q p ε P)
    (hd : ∀ i, |(c q p).d i| ≤ (7/4 : ℝ)) :
    ‖(c q p).D₀ (fun j => ((base q).change p j).V)‖ ≤ vCost P * ε^2 := by
  refine (along_norm (sigma_le he₁ h) hd
    (w := fun j => ((base q).change p j).V) h.dV).trans_eq ?_
  unfold vCost
  ring

theorem U_norm (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (W : Point → Col) (i : Axis)
    {ε P s : ℝ} (he : 0 < ε) (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P) :
    let G := PressureEnergy.Solution.graph q cut ν
    let p := affineClock t d₀ g x
    let a := lowerClockSlope t g x
    (∀ j, |G.d j p| ≤ (7/4 : ℝ)) → (∑ j, |a j| ≤ (1/4 : ℝ)) →
    ColumnBounds G p (W p) P ε s →
    ‖U G W t d₀ g i x‖ ≤ uCost P * s := by
  intro G p a hd ha hw
  let c₀ := G.c p
  have hP : 0 ≤ pCost P := by unfold pCost; positivity
  have hZ : ‖c₀.P (G.Z W p)‖ ≤ pCost P * (zCost P * s) :=
    (projection_norm he h _).trans (mul_le_mul_of_nonneg_left hw.Z hP)
  have hρ := rho_small (c := c₀) hd ha
  change ‖rho c₀ a • G.Y W i p - a i • c₀.P (G.Z W p)‖ ≤ _
  refine (norm_sub_le _ _).trans ((add_le_add (scalar_le hρ (hw.Y i))
    (scalar_le (axis_small ha i) hZ)).trans_eq ?_)
  unfold uCost
  ring

theorem remainder_norm (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (W : Point → Col) (i : Axis)
    {ε P s B : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P) :
    let G := PressureEnergy.Solution.graph q cut ν
    let p := affineClock t d₀ g x
    let a := lowerClockSlope t g x
    (∀ j, |G.d j p| ≤ (7/4 : ℝ)) → (∑ j, |a j| ≤ (1/4 : ℝ)) →
    ColumnBounds G p (W p) P ε s → CutBounds G t d₀ g x B →
    ‖remainder G W t d₀ g i x‖ ≤ rCost P B * s + 2 * (|g x| * ‖transverseError G W p i‖) := by
  intro G p a hd ha hw hcut
  let c₀ := G.c p
  let T := c₀.T (W p) (G.change p (.y i))
  let e := transverseError G W p i
  let V := c₀.D₀ (fun j => (G.change p j).V)
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have ht : 0 ≤ tCost P := by unfold tCost yCost; positivity
  have hv : 0 ≤ vCost P := by unfold vCost; positivity
  have hp : 0 ≤ pCost P := by unfold pCost; positivity
  have hs : 0 ≤ s := (mul_nonneg he.le (abs_nonneg _)).trans (hw.k i)
  have hT : ‖T‖ ≤ tCost P * s :=
    (hw.T (.y i)).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht he₁) hs)
  have hPT : ‖c₀.P T‖ ≤ pCost P * (tCost P * s) :=
    (projection_norm he h T).trans (mul_le_mul_of_nonneg_left hT hp)
  have hV : ‖(W p).k i • V‖ ≤ vCost P * s := by
    calc
      _ ≤ |(W p).k i| * (vCost P * ε^2) :=
        scalar_le le_rfl (change_velocity he₁ h hd)
      _ = vCost P * (ε * (ε * |(W p).k i|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (mul_nonneg he.le (abs_nonneg _)) he₁).trans (hw.k i)) hv
  have hρ := rho_small (c := c₀) hd ha
  have hI : ‖c₀.P T + e - (W p).k i • V‖ ≤
      pCost P * (tCost P * s) + ‖e‖ + vCost P * s :=
    (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hPT le_rfl)) hV)
  have hmain : ‖(rho c₀ a * g x) • (c₀.P T + e - (W p).k i • V)‖ ≤
      2 * B * (pCost P * tCost P + vCost P) * s + 2 * (|g x| * ‖e‖) := by
    have hρg : |rho c₀ a * g x| ≤ 2 * |g x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hρ (abs_nonneg _)
    refine (scalar_le hρg hI).trans ?_
    have hg := mul_le_mul_of_nonneg_right hcut.lapse
      (show (0:ℝ) ≤ 2 * (pCost P * tCost P + vCost P) * s by positivity)
    linarith only [hg]
  unfold remainder
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hmain (scalar_le hcut.rate' (hw.Y i))))
    (apply_le (hcut.projection' i) hw.Z)).trans_eq ?_)
  change _ + B * (zCost P * s) = rCost P B * s + 2 * (|g x| * ‖e‖)
  unfold rCost
  ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end

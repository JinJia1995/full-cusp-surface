import MHDFourCusp.TiltedLowerMaterialBalance
import MHDFourCusp.TiltedLowerQ0
import MHDFourCusp.SmallChange

/-!
# Pointwise estimates for the transported lower columns

All constants here come from the physical bounds on the chart and from
the affine cut. The derivative of the packed map is evaluated on the old
word before estimating it. In particular a derivative of its coefficients
does not have the cost of an extra derivative of the word.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec)
open PressureRows (Chart Axis D HasD dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The actual transverse errors, with the curl in the differentiated rows. -/
def transverseError (G : Graph) (W : Point → Col) (p : Point) (i : Axis) : State :=
  (G.c p).ehat (lowerCurlRows (G.c p) (Graph.diff W p)) i

def yCost (P : ℝ) : ℝ := 1 + P
def zCost (P : ℝ) : ℝ := P + 2 * (P * yCost P)
def tCost (P : ℝ) : ℝ := P + 2 * (P * yCost P + P^2)
def pCost (P : ℝ) : ℝ := 1 + P^2
def vCost (P : ℝ) : ℝ := P + P * P + 2 * (2 * P)
def uCost (P : ℝ) : ℝ := 2 * yCost P + pCost P * zCost P
def rCost (P B : ℝ) : ℝ :=
  2 * B * (pCost P * tCost P + vCost P) + B * yCost P + B * zCost P

theorem axis_two {f : Axis → ℝ} {k : ℝ} (h : ∀ i, f i ≤ k) :
    ∑ i, f i ≤ 2 * k := by
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add (h 0) (h 1)

theorem apply_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] F} {w : E} {a b : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖w‖ ≤ b) : ‖A w‖ ≤ a * b :=
  (A.le_opNorm _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem scalar_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} {w : E} {a b : ℝ} (ha : |s| ≤ a) (hb : ‖w‖ ≤ b) :
    ‖s • w‖ ≤ a * b := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ha hb (norm_nonneg _) ((abs_nonneg _).trans ha)

theorem axis_small {a : Axis → ℝ} (ha : ∑ i, |a i| ≤ (1/4 : ℝ)) (i : Axis) :
    |a i| ≤ 1 := by
  have hs : |a i| ≤ ∑ j, |a j| :=
    Finset.single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  linarith only [ha, hs]

theorem rho_small {c : Coeff} {a : Axis → ℝ}
    (hd : ∀ i, |c.d i| ≤ (7/4 : ℝ)) (ha : ∑ i, |a i| ≤ (1/4 : ℝ)) :
    |rho c a| ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := rho_bounds c a hd ha
  exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂])

theorem projection_norm {q : Chart} {p : Point} {ε P : ℝ} (he : 0 < ε)
    (h : SmallChange.Bounds q p ε P) (w : State) :
    ‖(c q p).P w‖ ≤ pCost P * ‖w‖ := by
  have hP : 0 ≤ P := zero_le_one.trans h.one
  change ‖w - (c q p).ℓ w • (c q p).R‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have hℓ := apply_le h.ell (le_refl ‖w‖)
  refine (add_le_add le_rfl (mul_le_mul hℓ h.R (norm_nonneg _)
    ((norm_nonneg _).trans hℓ))).trans_eq ?_
  unfold pCost
  field_simp
  ring

/-- Only the geometry slots are scaled in this norm. In the last two
bounds the factors of ε come from the coefficients themselves. -/
structure ColumnBounds (G : Graph) (p : Point) (w : Col) (P ε s : ℝ) : Prop where
  k : ∀ i, ε * |w.k i| ≤ s
  Y : ∀ i, ‖(G.c p).Y w i‖ ≤ yCost P * s
  Z : ‖(G.c p).Z w‖ ≤ zCost P * s
  T : ∀ j, ‖(G.c p).T w (G.change p j)‖ ≤ tCost P * ε * s

theorem column_bounds (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (p : Point)
    {ε P : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1) (h : SmallChange.Bounds q p ε P) (w : Q) :
    ColumnBounds (PressureEnergy.Solution.graph q cut ν) p (StripNorm.column w)
      P ε ‖SmallDensity.scaled ε w‖ := by
  let u := StripNorm.column w
  let c₀ := c q p
  let z := SmallDensity.scaled ε w
  let s := ‖z‖
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have hs : 0 ≤ s := norm_nonneg _
  have hv : ‖u.v‖ ≤ s :=
    (norm_fst_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have hw (i : Axis) : ‖u.w i‖ ≤ s :=
    (norm_le_pi_norm z.2.2.2 i).trans
      ((norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z)))
  have hk (i : Axis) : ε * |u.k i| ≤ s := by
    have hk' := (norm_le_pi_norm z.2.1.2 i).trans
      ((norm_snd_le z.2.1).trans ((norm_fst_le z.2).trans (norm_snd_le z)))
    change ‖ε * u.k i‖ ≤ s at hk'
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg he] using hk'
  have hY (i : Axis) : ‖c₀.Y u i‖ ≤ yCost P * s := by
    unfold Column.Coeff.Y
    refine (norm_sub_le _ _).trans ((add_le_add (hw i) ?_).trans_eq
      (show s + P * s = yCost P * s by unfold yCost; ring))
    calc
      _ ≤ |u.k i| * (P * ε^2) := scalar_le le_rfl h.V
      _ = P * (ε * (ε * |u.k i|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (mul_nonneg he (abs_nonneg _)) he₁).trans (hk i)) hP
  refine ⟨hk,hY,?_,?_⟩
  · change ‖c₀.Z u‖ ≤ zCost P * s
    unfold Column.Coeff.Z
    refine (norm_add_le _ _).trans ((add_le_add (apply_le h.M hv)
      ((norm_sum_le _ _).trans (axis_two fun i => apply_le (h.C i) (hY i)))).trans_eq ?_)
    unfold zCost
    ring
  · intro j
    let δ := (base q).change p j
    have hrow (i : Axis) :
        ‖δ.C i (c₀.Y u i) - u.k i • c₀.C i δ.V‖ ≤
          (P * yCost P + P^2) * ε * s := by
      have h₂ : ‖u.k i • c₀.C i δ.V‖ ≤ P^2 * ε * s := by
        calc
          _ ≤ |u.k i| * (P * (P * ε^2)) :=
            scalar_le le_rfl (apply_le (h.C i) (h.dV j))
          _ = (P^2 * ε) * (ε * |u.k i|) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hk i) (by positivity)
      refine (norm_sub_le _ _).trans ((add_le_add (apply_le (h.dC j i) (hY i)) h₂).trans_eq ?_)
      ring
    change ‖c₀.T u δ‖ ≤ tCost P * ε * s
    unfold Column.Coeff.T
    refine (norm_add_le _ _).trans ((add_le_add (apply_le (h.dM j) hv)
      ((norm_sum_le _ _).trans (axis_two hrow))).trans_eq ?_)
    unfold tCost
    ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end

import MHDFourCusp.TiltedGeometricMass
import MHDFourCusp.TiltedCellAbsorption
import MHDFourCusp.TiltedMassRegularity

/-! Relate the top current used in the signed evolution to the packed
cell norm. Lower words stay separate. We use the tilt comparison only
here, never in the coefficient of the signed evolution inequality. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology MeasureTheory
open PressureRows (Chart Eigen D Axis dy clockChange)
open PressureEnergy (Box event)
open Recovery.Product (pulledScaledRaw pulledScaledDensity pulledStateJet pulledPositionJet power)
open StripNorm (topWords topPower)
open Divergence (dt)
open scoped ContDiff Topology

def affineWordCompanion (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (α : Word) (x : Point) : ℝ :=
  let F := affineClock t d₀ g
  ‖(pulledStateJet q F α x).1‖^2 + (pulledPositionJet q F α x)^2 +
    affineGeometricCurrent q (entranceWordColumn q t d₀ g α) t d₀ g .t x

def entranceCellPackedLower (q : Chart) (F : Point → Point) (b : Box)
    (ε : ℝ) (m : ℝ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ α ∈ Hierarchy.lower N, m s ^ (2*power α) * b.mass (pulledScaledRaw q F ε N α) s

def entranceCellWordCompanions (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (b : Box) (m : ℝ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ α ∈ topWords Index N, m s ^ (2*topPower 3 N none α) *
    b.mass (affineWordCompanion q t d₀ g α) s

/-- Regularity follows from that of the same geometric current
used in the divergence identity. -/
theorem affine_word_companion_joint
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (α : Word) (b : Box)
    (hg : b.On (fun x => ContDiffAt ℝ 2 g x))
    (hSmooth : b.On (fun x => ContDiffAt ℝ ∞ (affineClock t d₀ g) x ∧
      Smooth q (affineClock t d₀ g x) ∧
      (base q).Smooth (entranceWordColumn q t d₀ g α) (affineClock t d₀ g x))) :
    b.Joint (affineWordCompanion q t d₀ g α) := by
  apply Box.Joint.of_at
  intro s hs z hz
  let x := event s z
  let F := affineClock t d₀ g
  let H₁ := entranceWordColumn q t d₀ g α
  obtain ⟨hF,hq,hH⟩ := hSmooth s hs z hz
  have hG := hg s hs z hz
  have hGdiff (j : PressureEnergy.Dir) :
      DifferentiableAt ℝ (fun y => geometricColumnCurrent q H₁ j (F y)) x :=
    (geometricColumn_diff q H₁ (F x) hq hH j).comp x (hF.differentiableAt (by simp))
  have hA (i : Axis) : DifferentiableAt ℝ (fun y => t y * D (dy i) g y) x := by
    have h := (hG.fderiv_right (m := 1) (by decide)).clm_apply (g := fun _ : Point => dy i)
      contDiffAt_const
    exact t.differentiableAt.mul (h.differentiableAt le_rfl)
  have hGeo : DifferentiableAt ℝ (affineGeometricCurrent q H₁ t d₀ g .t) x :=
    (hGdiff .t).sub (DifferentiableAt.sum (u := Finset.univ)
      (A := fun i y => (t y * D (dy i) g y) * geometricColumnCurrent q H₁ (.y i) (F y))
      (fun i _ => (hA i).mul (hGdiff (.y i))))
  have hP := jet_smooth (hq.graph.comp x hF) α
  have hW := jet_smooth (hq.packed.comp x hF) α
  exact ((hW.continuousAt.fst.norm.pow 2).add (hP.continuousAt.pow 2)).add hGeo.continuousAt

private theorem cut_mass_sum {b : Box} {s : ℝ} {f : Word → Point → ℝ}
    (A : Finset Word) (hf : ∀ α ∈ A, b.Joint (f α)) (hs : s ∈ Icc b.start b.stop) :
    b.mass (fun x => ∑ α ∈ A, f α x) s = ∑ α ∈ A, b.mass (f α) s := by
  simp only [PressureEnergy.Box.mass, Finset.mul_sum]
  exact integral_finset_sum A (fun α hα => (hf α hα).integrable hs)

theorem affine_packed_mass_from_signed_cell
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (b : Box) (m : ℝ → ℝ) (N : ℕ) (s : ℝ)
    {e : Eigen} {ε M H κ₀ : ℝ} {K : Set Q}
    (hε : 0 < ε) (he : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M H)
    (hm : 0 < m s) (hκ : 0 < κ₀) (ht : t dt = 1)
    (hs : s ∈ Icc b.start b.stop) :
    let F := affineClock t d₀ g
    b.On (fun x => ContDiffAt ℝ ∞ F x ∧ Smooth q (F x)) →
    (∀ z ∈ Icc b.lo b.hi, let x := event s z; let p := F x
      LowerMatrix.normalized ε (state q p) ∈ K ∧ q.J p ≤ 1 ∧
      (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) ∧
      (∀ i : Axis, |q.U p (v i.succ)| + ConeSpeed.speed (q.U p) ≤ 7/4) ∧
      κ₀ ≤ 1-(7/4 : ℝ)*∑ i : Axis, |t x * D (dy i) g x|) →
    (∀ α ∈ topWords Index N, b.Joint (affineWordCompanion q t d₀ g α) ∧
      b.Joint (affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g .t)) →
    κ₀ * b.mass (pulledScaledDensity q F ε N (m s)) s ≤
      κ₀ * entranceCellPackedLower q F b ε m N s +
        StripNorm.testedCost M H *
          (entranceCellWordCompanions q t d₀ g b m N s +
            entranceCellTop q t d₀ g b m N s) := by
  intro F hSmooth hCore hJoint
  let r := pulledScaledRaw q F ε N
  let U := affineWordCompanion q t d₀ g
  let V := fun α => affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g .t
  let L := StripNorm.testedCost M H
  let A := topWords Index N
  let w := fun α => m s ^ (2*power α)
  have hR (α : Word) : b.Joint (r α) :=
    Box.Joint.of_at (fun s' hs' z hz =>
      pulled_scaled_raw_continuousAt q F ε N α _ (hSmooth s' hs' z hz).1 (hSmooth s' hs' z hz).2)
  have hh (α : Word) (ha : α ∈ A) : κ₀ * b.mass (r α) s ≤
      L * (b.mass (U α) s + b.mass (V α) s) := by
    obtain ⟨hU,hV⟩ := hJoint α ha
    let f := fun x => κ₀*r α x
    let k := fun x => L*(U α x+V α x)
    have hLine : b.mass f s ≤ b.mass k s := by
      apply setIntegral_mono_on (((hR α).const_mul κ₀).integrable hs)
        (((hU.add hV).const_mul L).integrable hs) measurableSet_Icc
      intro z hz
      let x := event s z
      obtain ⟨hF,hSmoothq⟩ := hSmooth s hs z hz
      obtain ⟨hK,hJ,hInv,hSpeed,hSlope⟩ := hCore z hz
      have hValid : ∀ᶠ y in 𝓝 x, q.Valid (F y) :=
        hF.continuousAt.tendsto.eventually hSmoothq.valid_germ
      have hSlope' : (7/4 : ℝ)*∑ i : Axis, |t x * D (dy i) g x| ≤ 1 := by linarith only [hSlope,hκ]
      have hTop := entrance_top_state_geometry_density_reverse q t d₀ g x α N
        hε he hTest hK (StripNorm.mem_topWords.mp ha) ht hJ hValid hInv
        (hSmoothq.packed.comp x hF) hSpeed hSlope'
      have hRaw : 0 ≤ r α x := (StripNorm.base_nonneg _ _).trans
        (StripNorm.base_le _ _ hSmoothq.valid.positive.le)
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hSlope hRaw).trans hTop) (sq_nonneg _)
    unfold f k at hLine
    rwa [b.mass_const_mul, b.mass_const_mul, hU.mass_add hV hs] at hLine
  have hWeight (α : Word) (ha : α ∈ A) : power α = topPower 3 N none α := by
    unfold power StripNorm.lowPower topPower
    rw [StripNorm.mem_topWords.mp ha]
  have hPacked :
      b.mass (pulledScaledDensity q F ε N (m s)) s =
        (∑ α ∈ Hierarchy.lower N, w α * b.mass (r α) s) +
        ∑ α ∈ A, w α * b.mass (r α) s := by
    change b.mass (fun x => ∑ α ∈ Hierarchy.positive N, w α * r α x) s = _
    rw [cut_mass_sum _ (fun α _ => (hR α).const_mul (w α)) hs, Hierarchy.positive,
      Finset.sum_union (Hierarchy.separate N)]
    simp only [b.mass_const_mul,A]
  rw [hPacked, mul_add]
  unfold entranceCellPackedLower
  apply add_le_add_left
  rw [Finset.mul_sum]
  unfold entranceCellWordCompanions entranceCellTop
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun α ha => ?_
  rw [← hWeight α ha]
  change κ₀*(w α*b.mass (r α) s) ≤ L*(w α*b.mass (U α) s + w α*b.mass (V α) s)
  rw [mul_left_comm κ₀,← mul_add,mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (hh α ha) (Real.rpow_nonneg hm.le _)

end MHDFourCusp.MHD.PressureWord.Top

import MHDFourCusp.TiltedGeometricMass

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set MeasureTheory
open PressureRows (Chart)
open PressureEnergy (Box event)
open Recovery.Product

/-- Add the already measured top column, geometry and primal energies on
one fixed cut. The low-word density remains explicit; no comparison
constant enters the signed highest-order rate. -/
theorem full_cut_mass_from_top_and_lower
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (b : Box) (N : ℕ) (s m ε κ Q : ℝ)
    (hm : 0 < m) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hQ : 1 ≤ Q)
    (hs : s ∈ Icc b.start b.stop)
    (hD : b.Joint (pulledScaledDensity q (affineClock t d₀ g) ε N m))
    (hLow : let F := affineClock t d₀ g
      b.Joint (fun x => ∑ α ∈ Hierarchy.lower N, m ^ (2*power α)*pulledScaledRaw q F ε N α x))
    (hJ : ∀ z ∈ Icc b.lo b.hi, 0 ≤ q.J (affineClock t d₀ g (event s z)))
    (hTop : ∀ α ∈ StripNorm.topWords Index N, b.Joint
      (fun x =>
        let F := affineClock t d₀ g
        let H := entranceWordColumn q t d₀ g α
        ‖(pulledStateJet q F α x).1‖^2 + (pulledPositionJet q F α x)^2 +
          affineGeometricCurrent q H t d₀ g .t x + affineColumnCurrent q H t d₀ g .t x))
    (hbridge : ∀ α ∈ StripNorm.topWords Index N, ∀ z ∈ Icc b.lo b.hi,
      let x := event s z
      let F := affineClock t d₀ g
      let H := entranceWordColumn q t d₀ g α
      κ * pulledScaledRaw q F ε N α x ≤ Q *
        (‖(pulledStateJet q F α x).1‖^2 + (pulledPositionJet q F α x)^2 +
          affineGeometricCurrent q H t d₀ g .t x + affineColumnCurrent q H t d₀ g .t x)) :
    let F := affineClock t d₀ g
    let low := fun x => ∑ α ∈ Hierarchy.lower N, m ^ (2*power α)*pulledScaledRaw q F ε N α x
    let top := fun α x =>
      let H := entranceWordColumn q t d₀ g α
      ‖(pulledStateJet q F α x).1‖^2 + (pulledPositionJet q F α x)^2 +
        affineGeometricCurrent q H t d₀ g .t x + affineColumnCurrent q H t d₀ g .t x
    κ * b.mass (pulledScaledDensity q F ε N m) s ≤ Q *
      (b.mass low s + ∑ α ∈ StripNorm.topWords Index N, m ^ (2*power α)*b.mass (top α) s) := by
  intro F low top
  let S := StripNorm.topWords Index N
  let w := fun α => m ^ (2*power α)
  let G := fun x => ∑ α ∈ S, w α * top α x
  have hd : Disjoint (Hierarchy.lower N) S := by
    apply Finset.disjoint_left.mpr
    intro α ha hb
    have hl := StripNorm.mem_lowWords.mp (Finset.mem_of_mem_erase ha)
    have ht := StripNorm.mem_topWords.mp hb
    omega
  have hsum (W : Finset Word) (hW : W ⊆ S) :
      b.Joint (fun x => ∑ α ∈ W, w α * top α x) ∧
        b.mass (fun x => ∑ α ∈ W, w α * top α x) s =
          ∑ α ∈ W, b.mass (fun x => w α * top α x) s := by
    induction W using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨continuousOn_const, by simp [Box.mass]⟩
    | @insert α W hα ih =>
      have hC := (hTop α (hW (Finset.mem_insert_self ..))).const_mul (w α)
      obtain ⟨hi,hM⟩ := ih ((Finset.subset_insert α W).trans hW)
      simp only [Finset.sum_insert hα]
      exact ⟨hC.add hi, (hC.mass_add hi hs).trans (congrArg (_+·) hM)⟩
  obtain ⟨hG,hMass⟩ := hsum S (Finset.Subset.rfl)
  change b.Joint G at hG
  change b.mass G s = _ at hMass
  simp only [b.mass_const_mul] at hMass
  have hPoint (z : PressureEnergy.Space) (hz : z ∈ Icc b.lo b.hi) :
      κ * pulledScaledDensity q F ε N m (event s z) ≤ Q * (low (event s z) + G (event s z)) := by
    let x := event s z
    have heq : pulledScaledDensity q F ε N m x =
        low x + ∑ α ∈ S, w α * pulledScaledRaw q F ε N α x := by
      unfold pulledScaledDensity Hierarchy.positive
      rw [Finset.sum_union hd]
    have hpos : 0 ≤ low x := by
      refine Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hm.le _) ?_
      exact (StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ (hJ z hz))
    rw [heq,mul_add κ,mul_add Q]
    refine add_le_add (mul_le_mul_of_nonneg_right (hκ₁.trans hQ) hpos) ?_
    change κ * (∑ α ∈ S, w α * pulledScaledRaw q F ε N α x) ≤
      Q * (∑ α ∈ S, w α * top α x)
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun α ha => ?_
    rw [mul_left_comm κ, mul_left_comm Q]
    exact mul_le_mul_of_nonneg_left (hbridge α ha z hz) (Real.rpow_nonneg hm.le _)
  have hi : b.mass (fun x => κ * pulledScaledDensity q F ε N m x) s ≤
      b.mass (fun x => Q * (low x + G x)) s := by
    apply setIntegral_mono_on ((hD.const_mul κ).integrable hs)
      (((hLow.add hG).const_mul Q).integrable hs) measurableSet_Icc
    intro z hz
    exact mul_le_mul_of_nonneg_left (hPoint z hz) (sq_nonneg _)
  rw [b.mass_const_mul,b.mass_const_mul,hLow.mass_add hG hs,hMass] at hi
  exact hi

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.full_cut_mass_from_top_and_lower

import MHDFourCusp.TiltedMovingSoftEnergy
import MHDFourCusp.TiltedMovingSoftMass
import MHDFourCusp.TiltedJointUncut

/-!
# Uncut lower mass without shrinking the label cell

The original collar bounds cover the whole set where the energy
weight is less than one. This gives an uncut estimate at each order
on the same cell. No new pressure chart is needed.
-/
set_option autoImplicit false
set_option maxRecDepth 7900
set_option maxHeartbeats 4000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set MeasureTheory
open PressureEnergy (Box event)
open Recovery.Product
open Higher (plainDensity plainRaw plain_le density_nonneg)
open scoped ContDiff

variable {k : Cut} {b : Box} {n : ℕ} {w : ℝ → ℝ} {ε M L H η s B E r : ℝ}
  {A D : PressureEnergy.Space}

theorem plain_integrable (n : ℕ) (ε r : ℝ)
    (hg : ∀ z ∈ Icc b.lo b.hi, k.Germs (event s z)) :
    Integrable (fun z : Cell b => plainDensity k.q k.F ε n r (event s z))
      (Cusp.Cell.cellVolume b.lo b.hi) := by
  let x := fun z : Cell b => event s z
  have hx : Continuous x := Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
  have hF (z : Cell b) : ContDiffAt ℝ ∞ k.F (event s z) := by
    unfold F affineClock PressureRows.clockChange
    exact (contDiffAt_id.add ((k.t.contDiff.contDiffAt.mul
      ((hg z z.property).lapse.sub contDiffAt_const)).smul contDiffAt_const)).add contDiffAt_const
  have cont (α : Word) : Continuous (fun z : Cell b => plainRaw k.q k.F ε n α (x z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (pulled_scaled_raw_continuousAt k.q k.F ε (n+1) α _ (hF z)
      (hg z z.property).smooth).comp (f := x) (x := z) hx.continuousAt
  have hc : Continuous (fun z : Cell b => plainDensity k.q k.F ε n r (event s z)) :=
    continuous_finset_sum _ fun α _ => continuous_const.mul (cont α)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem volume_le (hsub : Icc b.lo b.hi ⊆ Icc A D) :
    (Cusp.Cell.cellVolume b.lo b.hi).real univ ≤ volume.real (Icc A D) := by
  rw [measureReal_def,Cusp.Cell.cellVolume,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,image_univ,Subtype.range_coe]
  exact ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne (measure_mono hsub)

theorem Regular.lower_uncut (h : k.Regular b) (hs : s ∈ Icc b.start b.stop)
    (hp : ∀ z ∈ Icc b.lo b.hi, k.AtPoint ε M L (event s z))
    (hg : ∀ z ∈ Icc b.lo b.hi, k.Germs (event s z))
    (hsub : Icc b.lo b.hi ⊆ Icc A D) (hn : 23 ≤ n) (hN : n+1 ≤ k.N) (he₁ : ε ≤ 1)
    (hH : 0 ≤ H) (hη : 0 < η) (hw : w s ∈ Ioc 0 1) (hcap : w s ≤ H*ε^50)
    (current : k.lowerEnergy b n w s ≤ E)
    (floor : ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
      η*ε^4 ≤ k.q.J (k.F (event s z)))
    (collar : k.CollarJets b B) :
    let d := fun z : Cell b => plainDensity k.q k.F ε n (w s) (event s z)
    Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
      (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ uncutPrice n M L E H η B A D := by
  intro d
  obtain ⟨_,_,_,hT,_⟩ := (hp b.lo (left_mem_Icc.mpr b.sides)).test
  have hcost : 0 ≤ cost M L := zero_le_one.trans (cost_one hT.major hT.metric)
  let ν := Cusp.Cell.cellVolume b.lo b.hi
  let avg := fun z => b.weight z * k.lowerDensity n (w s) (event s z)
  let H₀ := fun z : Cell b => cost M L * avg z.val
  let C : ℝ := (Hierarchy.positive n).card * ((8+2*(H/η))*B^2)
  have hC : 0 ≤ C := by unfold C; positivity
  have raw : Integrable d ν := plain_integrable n ε (w s) hg
  have hi : Integrable (fun z : Cell b => avg z.val) ν :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
      ((h.lower_joint hN (w s)).integrable hs)
  have h₀ : Integrable H₀ ν := hi.const_mul _
  have hc : Integrable (fun _ : Cell b => C) ν := integrable_const _
  have pt (z : Cell b) : d z ≤ H₀ z + C := by
    have pos : 0 ≤ H₀ z := mul_nonneg hcost (mul_nonneg (sq_nonneg _)
      ((hp z z.property).lowerDensity_nonneg n hw.1.le))
    have good : 0 ≤ k.q.J (k.F (event s z)) := (hg z z.property).smooth.valid.positive.le
    by_cases active : b.weight z < 1
    · refine le_trans ?_ (le_add_of_nonneg_left pos)
      have jets := collar s hs z z.property (Or.inl active)
      have bound := uncut_collar_density (k := {k with N := n}) (x := event s z) hn
        ⟨(hp z z.property).positive,he₁⟩ hw hH hη hcap (floor z z.property active)
        (hp z z.property).spacing (B := B) (fun α ha hl => jets α ha (hl.trans ((Nat.le_succ n).trans hN)))
      exact (plain_le k.q k.F ε n _ hw.1.le good).trans bound
    refine le_trans ?_ (le_add_of_nonneg_right hC)
    have cmp := (hp z z.property).lower_compare (by omega : 0 < n) hN hw.1.le
    exact cmp.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ((hp z z.property).lowerDensity_nonneg n hw.1.le)
        (le_of_not_gt active)) hcost)
  have bound := integral_mono raw (h₀.add hc) pt
  change _ ≤ ∫ z : Cell b, H₀ z + C ∂ν at bound
  have eq : (∫ z : Cell b, avg z.val ∂ν) = k.lowerEnergy b n w s := by
    rw [← h.lower_mass hN w hs]
    exact integral_subtype_comap measurableSet_Icc avg
  rw [integral_add h₀ hc,integral_const,smul_eq_mul] at bound
  unfold H₀ at bound
  rw [integral_const_mul,eq] at bound
  exact ⟨raw,bound.trans (add_le_add (mul_le_mul_of_nonneg_left current hcost)
    (mul_le_mul_of_nonneg_right (volume_le hsub) hC))⟩

#print axioms plain_integrable
#print axioms Regular.lower_uncut
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end

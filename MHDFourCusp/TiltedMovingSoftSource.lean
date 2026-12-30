import MHDFourCusp.TiltedChartTrial
import MHDFourCusp.TiltedMovingSoftSobolev
import MHDFourCusp.TiltedMaterialShrinkBox

/-!
# Initial layer on the actual maximal trial

The clock, upper spacing bound and paid density are all conclusions.
The prefix mass uses exactly the field and pressure coordinates of
the trial, including its true top inverse-spacing summand.
-/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Cusp.Cell Cusp.Chain Set Filter Topology MeasureTheory
open FullBoundary (Problem Development)
open PressureRows (Chart)
open MaterialShrink (energyUnits normalUnits samples)
open Higher (ScaleMass base level level_top base_at_one)
open Recovery.Product (pulledScaledDensity positive_mem)
open scoped ContDiff

theorem Budget.starting_mass (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
      let f := state d.q ∘ d.F
      let L := Cartesian.spatial 2
      let m := packedMin a b L Cartesian.e none f
      ∀ t ∈ Ico 0 d.T,
        Time.Clock m 0 t (clockFactor i*ε) ∧
        ∀ s ∈ Icc 0 t,
          let D := fun y : Icc a b => pulledScaledDensity d.q d.F ε d.N (m s) (atLabel s y)
          (∀ y : Icc a b, m s ≤ d.q.J (d.F (atLabel s y)) ∧ d.q.J (d.F (atLabel s y)) ≤ 1) ∧
          Integrable D (cellVolume a b) ∧ (∫ y, D y ∂cellVolume a b) ≤ w.E ∧
          ScaleMass a b L Cartesian.e none (s • Cartesian.e none) f (energyUnits ε) (m s)
            (Higher.base (Higher.level d.N d.N) (m 0) (m s)) w.E d.N := by
  let H := (51/50:ℝ)*i.k
  have hH : 0 ≤ H := mul_nonneg (by norm_num) i.k_pos.le
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,packed_clock (X := State) w.A w.C
    (Cartesian.spatial 2) Cartesian.e none some (fun _ => Option.some_ne_none _)
    (fun j => Cartesian.spatial_single j) w.E H w.Δ w.area w.B₀ w.J₀ hH w.hΔ w.ha w.hB i]
    with ε he clock
  intro P u q₀ t₀ a b g d f L m t ht
  have width : w.Δ*ε^2 ≤ b 0-a 0 := by
    linarith only [d.left,d.right,mul_pos w.hΔ (pow_pos he.1 2)]
  have cap : m 0 ≤ H*ε^50 := d.low.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.1.le he.2.le (by decide)) hH)
  have inc : Icc 0 t ⊆ Ico 0 d.T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hle : a ≤ b := fun j => (d.sides j).le
  letI : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hle⟩⟩
  have near (s) (hs : s ∈ Icc 0 t) (y : Icc a b) := (d.data s (inc hs) y).2.2.2.1
  let q := fun β => jet β (d.q.Φ ∘ d.F)
  let J := spacingJet a b L Cartesian.e none f []
  let V := spacingJet a b L Cartesian.e none f [none]
  obtain ⟨J',V',slab,eq⟩ := packed_slab (L := L) (e := Cartesian.e) (t := none) (f := f)
    hle near
  have start := left_mem_Icc.mpr ht.1
  have pay (v) (hv : v ∈ Icc 0 t) (hc : Time.Clock m 0 v (clockFactor i*ε))
      (upper : ∀ s ∈ Icc 0 v, ∀ y, J' s y ≤ 1)
      (dr : ∀ s ∈ Icc 0 v, ∀ y, |V' s y - V' 0 y| ≤ 2*ε^5) :=
    d.paid v (inc hv) hc (fun s hs y =>
      (eq s (Icc_subset_Icc_right hv.2 hs) y).1.symm.trans_le (upper s hs y))
      (fun s hs y => by
        have hit := dr s hs y
        rw [(eq s (Icc_subset_Icc_right hv.2 hs) y).2,(eq 0 start y).2] at hit
        exact hit)
  obtain ⟨hc,upper,dr,_⟩ := clock a b d.sub d.sides width d.area 0 t m d.N f
    (fun x => (f x).2.1.1) q J' V' ht.1 d.order cap slab
    (fun s hs y => ⟨(eq s hs y).1,(eq s hs y).2,
      ((d.data s (inc hs) y).1.valid.positive.trans_eq (eq s hs y).1.symm),near s hs y⟩)
    (fun y => by
      rw [(eq _ start y).1,(eq _ start y).2]
      exact ⟨d.cap y,d.rate y⟩)
    d.jets pay
  have full := pay t (right_mem_Icc.mpr ht.1) hc upper (fun s hs y =>
    (dr s hs y).trans (by linarith only [pow_pos he.1 5]))
  refine ⟨hc,?_⟩
  intro s hs D
  have bounds (y : Icc a b) : m s ≤ d.q.J (d.F (atLabel s y)) ∧ d.q.J (d.F (atLabel s y)) ≤ 1 :=
    ⟨((slab.least _ hs).2 ⟨y,rfl⟩).trans_eq (eq s hs y).1,
      (eq s hs y).1.symm.trans_le (upper s hs y)⟩
  have paid := full s hs
  refine ⟨bounds,paid.1,paid.2,?_⟩
  rw [level_top (show 0 < d.N from lt_of_lt_of_le (by decide : 0 < 16) d.order),base_at_one]
  exact MaterialShrink.mass_of_strip a b L Cartesian.e none (s • Cartesian.e none) f
    (energyUnits ε) (m s) w.E d.N (Hierarchy.positive d.N)
    (fun y => d.q.J (d.F (atLabel s y))) (fun β y => q β (atLabel s y)) (hc.pos _ hs).le
    (fun y => (bounds y).1) (fun y => (bounds y).2) (fun _ ha hn => positive_mem ha hn) paid

#print axioms Budget.starting_mass
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end


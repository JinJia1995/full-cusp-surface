import MHDFourCusp.TiltedMovingSoftSource
import MHDFourCusp.TiltedMovingSoftLow

/-!
# A first change of derivative weights on the actual trial

The same threshold works on all inner label cells of a prescribed
minimum size. The first application on the full cell recovers a
stronger normalized jet bound directly from the trial and its clock.
-/
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8300
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Cusp.Cell Cusp.Chain Set Filter Topology MeasureTheory
open FullBoundary (Problem Development)
open PressureRows (Chart)
open MaterialShrink (energyUnits normalUnits smooth_on_slice energyUnits_lower normalUnits_upper)
open Higher (ScaleMass base level next_window)
open Recovery.Product (low)
open scoped ContDiff

theorem Budget.lower_window (w : Budget) (i : Family) (E : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
      let f := state d.q ∘ d.F
      let L := Cartesian.spatial 2
      let m := packedMin a b L Cartesian.e none f
      ∀ l h : Strip.Point 2, Icc l h ⊆ Icc a b → (∀ j, l j < h j) →
        w.Δ*ε^2 ≤ h 0 - l 0 → w.area ≤ (h 1 - l 1)*(h 2 - l 2) →
      ∀ t ∈ Ico 0 d.T, ∀ n : ℕ, 5 ≤ n → n+1 ≤ d.N →
        (∀ s ∈ Icc 0 t, ScaleMass l h L Cartesian.e none (s • Cartesian.e none) f (energyUnits ε)
          (m s) (Higher.base (Higher.level d.N (n+1)) (m 0) (m s)) E (n+1)) →
        ∀ s ∈ Icc 0 t, ∀ y : Icc l h, ∀ β : Word, 2*β.length ≤ n+2 →
        Higher.base (Higher.level d.N n) (m 0) (m s) ^ low β *
          ‖jet β (normalUnits ε ∘ f) (atLabel s y)‖ ≤ w.B₀+1 := by
  let H := (51/50:ℝ)*i.k
  have hH : 0 ≤ H := mul_nonneg (by norm_num) i.k_pos.le
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.starting_mass i,
    next_window (F := Q) w.A w.C (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j) E H (clockFactor i)
      w.Δ w.area w.B₀ hH (clockFactor_pos i) w.hΔ w.ha w.hB] with ε he start win
  intro P u q₀ t₀ a b g d f L m l h sub sides width area t ht n hn hN mass s hs y β len
  have cap : m 0 ≤ H*ε^50 := d.low.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.1.le he.2.le (by decide)) hH)
  have clock := (start d t ht).1
  let p := fun x : Icc l h => (⟨x.val,sub x.property⟩ : Icc a b)
  have smooth (v : ℝ) (hv : v ∈ Icc 0 t) :=
    smooth_on_slice (a := l) (b := h) (L := L) (v := v • Cartesian.e none) (f := f)
      (fun x => (d.data v ⟨hv.1,hv.2.trans_lt ht.2⟩ (p x)).2.2.2.1)
  have scale (v) (hv : v ∈ Icc 0 t) (x : Icc l h) (α : Word) :
      jet α (normalUnits ε ∘ f) (atLabel v x) = normalUnits ε (jet α f (atLabel v x)) := by
    obtain ⟨q,hq,eq⟩ := smooth v hv
    have ee : normalUnits ε ∘ q =ᶠ[𝓝 (atLabel v x)] normalUnits ε ∘ f :=
      (eq x).mono fun _ e => congrArg (normalUnits ε) e
    unfold jet
    rw [← (Germ.mixed_eventuallyEq Cartesian.e α ee).self_of_nhds,MaterialShrink.linear_mixed Cartesian.e _ _ hq]
    exact congrArg (normalUnits ε) (Germ.mixed_eventuallyEq Cartesian.e α (eq x)).self_of_nhds
  have first (x : Icc l h) (α : Word) (ha : α.length ≤ 13) :
      ‖normalUnits ε (jet α f (atLabel 0 x))‖ ≤ w.B₀ := by
    rw [← scale _ (left_mem_Icc.mpr ht.1)]
    exact d.jets (p x) α ha
  have hit := win l h (sub.trans d.sub) sides width area 0 t _ m n d.N f
    (energyUnits ε) (normalUnits ε) he.2.le le_rfl hn hN cap clock
    (energyUnits_lower he.1 he.2.le) (normalUnits_upper he.1 he.2.le)
    smooth mass first s hs y β len
  rw [Cut.shrink_low_eq] at hit
  rw [scale s hs]
  exact hit

theorem Budget.first_lower (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
      let f := state d.q ∘ d.F
      let L := Cartesian.spatial 2
      let m := packedMin a b L Cartesian.e none f
      ∀ s ∈ Ico 0 d.T, ∀ y : Icc a b, ∀ β : Word, 2*β.length ≤ d.N+1 →
        Higher.base (Higher.level d.N (d.N-1)) (m 0) (m s) ^ low β *
          ‖jet β (normalUnits ε ∘ f) (atLabel s y)‖ ≤ w.B₀+1 := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.starting_mass i,w.lower_window i w.E]
    with ε he start lower
  intro P u q₀ t₀ a b g d f L m s hs y β len
  have width : w.Δ*ε^2 ≤ b 0-a 0 := by
    linarith only [d.left,d.right,mul_pos w.hΔ (pow_pos he.1 2)]
  have order := d.order
  have eq : d.N-1+1 = d.N := by omega
  refine lower d a b (Subset.rfl) d.sides width d.area s hs (d.N-1)
    (by omega) eq.le ?_ s (right_mem_Icc.mpr hs.1) y β (by omega)
  intro v hv
  rw [eq]
  exact ((start d s hs).2 v hv).2.2.2

#print axioms Budget.lower_window
#print axioms Budget.first_lower
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

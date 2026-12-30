import MHDFourCusp.TiltedRowTopCost
import MHDFourCusp.EntrancePureSpatialCurrent
import MHDFourCusp.EntranceSpatialNormalPaid

/-!
# The normal input of a spatial singleton

The lower word has length N−1 and belongs to the lower hierarchy.
Use its actual equation for normal recovery. The recovered normal
input costs 3/10 and its test costs 1/2. The clock-jet bound is a
separate parameter, so the constant is uniform in the amplitude.
-/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology Set
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

def spatialEntry (α : Word) (i j : Index) :=
  d.g d.x • (-(α.count i : ℝ) • frozenFineTest (c d.q d.p)
    (step i d.topOperator d.x (Pi.single j (pulledStateJet d.q d.F (j :: α.erase i) d.x))))

theorem spatial_split (h : d.Regular) (α : Word) :
    d.topSpatial α = ∑ i ∈ spatialLetters, (d.spatialEntry α i normalIndex +
      ∑ k : Axis, d.spatialEntry α i (sideIndex k)) := by
  have he := entrance_pure_spatial_fine_current d.q d.t d.d₀ d.g d.x α h.smooth
    h.state_smooth h.clock_smooth h.lapse.ne' h.slope_smooth
  dsimp only at he
  simp only [fineTestMap_apply] at he
  unfold topSpatial topMap
  rw [fineTestMap_apply]
  exact he

theorem erase_lower {α : Word} {i : Index} (hn : 3 ≤ d.N) (ha : α.length = d.N)
    (hi : i ∈ α) : α.erase i ∈ d.I := by
  have hl := (Recovery.removed hi ha).1
  exact Finset.mem_erase.mpr ⟨List.ne_nil_of_length_pos (by omega),StripNorm.mem_lowWords.mpr (by omega)⟩

theorem normal_input (b : TopBasis) (n : TopOrder) (D T : ℝ)
    (hc : IsCompact b.K) (hr : ∀ z ∈ b.K, (symbols b.e).RegularAt z)
    (hu : 1 ≤ n.U) (hn : 23 ≤ n.N) :
    ∃ C : ℝ, ∀ (v : NativeData), v.basis = b → v.order = n → v.TopRegular D T →
      ∀ (α : Word) (i : Index), α.length = v.N → i ∈ α →
      v.m^(power α+3/10) * ‖(pulledStateJet v.q v.F (normalIndex :: α.erase i) v.x).2.2‖ ≤ C*v.S := by
  obtain ⟨C₀,C₁,_,_,h⟩ := entrance_normal_strong_paid b.e n.N n.U hc hu hr
  refine ⟨T*(1+2+1/2+C₀+T*C₁),?_⟩
  intro v hb ho hv α i ha hi
  subst b n
  have r := hv.regular
  have hn' : 3 ≤ v.N := le_trans (by decide : 3 ≤ 23) hn
  have hx : |(v.g v.x)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr r.lapse),inv_le_iff_one_le_mul₀ r.lapse]
    linarith only [hv.lapse]
  -- The normal solve uses the divided slope. The row tilt controls
  -- only the numerator, so the reciprocal lapse costs a factor two.
  have hy (j : Axis) : |entranceClockSlope v.t v.g j v.x| ≤ 1/2 := by
    have hy₀ : |v.a j| ≤ 1/4 :=
      (Finset.single_le_sum (f := fun k => |v.a k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans r.tilt
    change |v.a j / v.g v.x| ≤ 1/2
    rw [div_eq_mul_inv,abs_mul]
    exact (mul_le_mul hy₀ hx (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  obtain ⟨gap⟩ := hv.gap
  exact h v.q v.t v.d₀ v.g v.x α i v.m v.ε T 2 (1/2) T
    r.lower r.min r.spacing r.amp r.amp_le r.units r.center ha (v.central_weight hn ha).2
    hi hn' r.time r.normal r.side r.clock r.inverse (r.word_diff _ (v.erase_lower hn' ha hi))
    r.clock_smooth r.slope_smooth r.valid r.state_smooth r.smooth gap hx hy hv.inverse
    r.normalized r.low_jets hv.positive hv.branches

def UniformEntry (b : TopBasis) (n : TopOrder) (D T C : ℝ) (j : Index) : Prop :=
  ∀ (v : NativeData), v.basis = b → v.order = n → v.TopRegular D T →
    ∀ (α : Word) (i : Index), α.length = v.N → i ∈ α → i ≠ none →
      v.topAbs α (v.spatialEntry α i j) ≤ v.fee C

theorem normal_uniform (b : TopBasis) (n : TopOrder) (D T : ℝ)
    (hc : IsCompact b.K) (hr : ∀ z ∈ b.K, (symbols b.e).RegularAt z)
    (hu : 1 ≤ n.U) (hn : 23 ≤ n.N) :
    ∃ C, 0 ≤ C ∧ UniformEntry b n D T C normalIndex := by
  obtain ⟨C,hinput⟩ := normal_input b n D T hc hr hu hn
  obtain ⟨C₀,h₀,h⟩ := entrance_spatial_normal_fine_pair b.e n.N n.U hc hu hr
  refine ⟨|b.common*(n.N*(C₀*max 1 C))|,abs_nonneg _,?_⟩
  intro v hb ho hv α i ha hi _
  have hw := hinput v hb ho hv α i ha hi
  subst b n
  have r := hv.regular
  have H := h v.q v.t v.d₀ v.g v.x α i v.m v.ε v.M v.L v.G₀ v.A₀ C
    r.lower r.min r.spacing r.amp r.amp_le r.units r.test r.center hi ha
    r.time r.valid r.inverse r.smooth r.state_smooth r.clock_smooth r.slope_smooth
    r.normalized r.low_jets r.lapse_le ((norm_nonneg (v.f.A v.p)).trans r.metric) (v.form_top r) hw
  change v.topAbs α (v.spatialEntry α i normalIndex) ≤
    v.m ^ (-(4/5:ℝ)) * (6*v.A₀*(v.testSize*v.S*(v.G₀*(α.count i:ℝ)*
      ‖fineTestMap v.normalizedCoeff‖*C₀*max 1 C*v.S))) at H
  have hs : 0 ≤ C₀*max 1 C := mul_nonneg h₀ (zero_le_one.trans (le_max_left _ _))
  have hx := mul_le_mul_of_nonneg_right (v.count_top ha i) hs
  refine H.trans (le_trans ?_ (v.fee_abs r _))
  refine le_trans (le_of_eq ?_) (v.charge r (s := -(4/5:ℝ)) le_rfl
    (v.fine_factor r) (mul_nonneg (Nat.cast_nonneg _) hs) hx)
  unfold fineFactor
  ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.normal_input
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.normal_uniform

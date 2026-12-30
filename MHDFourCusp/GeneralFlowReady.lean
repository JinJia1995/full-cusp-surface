import MHDFourCusp.TiltedMovingSoftReady
import MHDFourCusp.GeneralFlowCanonical

/-!
# Weighted lower layers with the actual curvature reserve
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open PressureRows (Eigen Chart)
open PressureEnergy (Space)
open CartesianEnergy (bottom)
open MHDFourCusp.Terminal.ClockVariation (cutoff variation_on_parent)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace narrow_incoming restrictFace)
open MeasureTheory

variable {i : Family} {e : Eigen} {K W : Set Q} {t : Point →L[ℝ] ℝ} {Ξ : ClockProfiles}
  {D V ρ d B₀ G₀ L₁ H₁ Λ ν₀ Δ : ℝ} {N n : ℕ}

variable {Z : ℝ}

def LayerSetup.fieldProgram {κ : ℝ} (hκ : 0 < κ) (p : LayerSetup e K W t Ξ D V ρ d N B₀)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hB : 0 ≤ B₀) (plan : LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) (max Λ p.height) ν₀ Δ)
    (hZ : 0 ≤ Z) (Y E : ℝ) : LayerPlan :=
  { p.program ht hb hy hB plan hZ Y E with
    η := fieldFloor κ (Δ/2)
    hη := fieldFloor_pos hκ (half_pos plan.width) }

theorem LayerSetup.fieldReady {κ : ℝ} (hκ : 0 < κ) (p : LayerSetup e K W t Ξ D V ρ d N B₀)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hB : 0 ≤ B₀) (plan : LowerMatrix.Plan G₀ L₁ H₁ (i.k/2) (max Λ p.height) ν₀ Δ) (Y E : ℝ)
    (hN : 1 ≤ N) (hD : 0 ≤ D) (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) (hspeed : ∀ u : State, fieldDistance u ≤ r →
      ∀ j, PressureEnergy.axis u j ≤ 7/4)
    (hZ : 0 ≤ Z) (variation : ∀ {δ s : ℝ} (hw : 0 < δ) (hs : 0 ≤ s), δ ≤ d →
      Hierarchy.cutVariation (entryBox hw hs) ≤ Z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ K₀ G : ℝ, RateMargin i ε K₀ G → ∀ ψ, Ξ.Mem ψ →
      (∀ y (s : ℝ), ψ (y + s • dt) = ψ y) → (∀ y (s : ℝ), ψ (y + s • db) = ψ y) →
    ∀ (hw : 0 < Δ*ε^2) (s : ℝ) (hs : 0 ≤ s) (k : Cut) (B : Box) (w : RowBounds),
      let b := entryBox hw hs
      let m := cutMinimum b (k.q.J ∘ k.F)
      Δ*ε^2 ≤ d → s ≤ 2*ε^50 → k.N = N → k.t = t → k.q.e = e.scaled ε →
      k.ν = ν₀/ε → LowerMatrix.Profile k.cut (Δ*ε^2) →
      k.EntryData b B i ψ (Δ*ε^2) ε K₀ G →
      (∀ z ∈ Icc B.lo B.hi, let v := event B.start z
        SmallCoefficient.Low k.q v ε D ∧ fieldDistance (k.q.U v) ≤ r/2 ∧
        ‖(state k.q v).2.1.2‖ ≤ 1/2) →
      k.Regular b → k.CollarJets b Y → w.region = K → w.low = B₀+1 →
      Time.Clock m 0 s (clockFactor i*ε) → b.On (fun x => k.FirstDrift x ε) →
      b.On (fun x => k.PressureJets w x (m (x none)) ε (V+1) ρ) →
      k.EntryLow b ε B₀ → k.energy b m 0 ≤ E →
      (∀ v ∈ Icc (0:ℝ) s, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
        fieldFloor κ (Δ/2)*ε^4 ≤ k.q.J (k.F (event v z))) →
      WeightedCell (p.fieldProgram hκ ht hb hy hB plan hZ Y E) k b m ε := by
  have hX := entryParent_compact d
  obtain ⟨C,hC,profile⟩ := short_profile_family t Ξ hX D

  have small : ∀ᶠ ε : ℝ in 𝓝 0, ε^2 < min (r/2) (1/2) :=
    (show ContinuousAt (fun x : ℝ => x^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using lt_min (half_pos hr) (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [profile,EntryData.shrinking_geometry Δ hd,
    Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds] with ε hpr geo he sm
  intro K₀ G rate ψ mem htime hnormal hw s hs k B w b m width stop len hkt heq hν hcut entry hdata
    reg col wk wu clock drift jets init start floor
  have hψ := mem.smooth
  have kb : k.t db = 0 := hkt.symm ▸ hb
  have ky : ∀ j : Axis, k.t (dy j) = 0 := by rw [hkt]; exact hy
  have hi : b.On (fun x => k.FieldIncoming x ε D (i.k/2) r) :=
    entry.incoming_of_face_fields rate.face
      (lt_min_iff.mp sm).1.le (lt_min_iff.mp sm).2.le hdata
  have hs₁ : s ≤ 1 := by
    have hpow : ε^50 ≤ ε^2 := pow_le_pow_of_le_one he.1.le he.2.le (by decide)
    linarith only [hpow,(lt_min_iff.mp sm).2,stop]
  have hx := entryBox_on_parent hw hs width hs₁
  have short := entry.short_window he.1 clock
  have hp := entry.lapse
  have pr : ∀ x ∈ entryParent d, |k.t x| ≤ 2*ε^50 →
      1/2 ≤ k.g x ∧ ∀ j : Axis, |k.a x j| ≤ C*ε^5 := by
    unfold a
    rw [hkt,hp]
    exact hpr.2.2 ψ mem
  have lapse : b.On (fun x => 1/2 ≤ k.g x) :=
    fun u hu z hz => (pr _ (hx u hu z hz) (short u hu z hz)).1
  have hcal : p.w.Calibration k.t ψ (entryParent d) W k.N p.M p.L p.P p.A p.H p.R
      (D+1) (V+1) ρ p.J := by
    rw [hkt,len]
    exact p.rows ψ mem
  have hj : b.On (fun x => k.PressureJets p.w x (m (x none)) ε (V+1) ρ) :=
    fun u hu z hz => (jets u hu z hz).move (wk.trans p.region.symm) (wu.trans p.low.symm).le
  obtain ⟨label,inc,wide,area⟩ := geo entry
  have box := material_box_from_entry_fields (m := m) hcal hp hψ htime hnormal entry.time kb ky
    he.1 he.2.le (by rw [p.eigen]; exact heq) (by omega) hD p.hH hC hpr.1 hpr.2.1
    pr hspeed hx short hi drift hj ((p.reserve plan).2.2 k len) hν hcut label
  have side : ∀ j, b.lo j < b.hi j := Fin.cases (sub_pos.mp (hw.trans_le wide)) b.period
  have normal := fun x => invariant_derivative ψ x db (hψ.differentiable (by simp) x) (hnormal x)
  refine ⟨len,hkt,⟨ψ,mem,entry.fixed,normal,hp⟩,hν,⟨inc,side,wide,area⟩,clock,
    entry.initial_cap_sharp,fun z _ => cutoff_weight (entryBox_cutoff hw hs) z,variation hw hs width,
    hx,lapse,init,start,?_,reg,⟨_,_,box⟩,col,floor⟩
  exact fun u hu z => material_packed_near (profile_smooth hp hψ) (entry.chart u hu z z.property)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.LayerSetup.fieldReady

import MHDFourCusp.TiltedRestartPencilRoom
import MHDFourCusp.TiltedBufferedLabelRestart
import MHDFourCusp.EntranceCellSpectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Finite-energy restart supplies regular local pressure charts
at every restarted interior label, not only pointwise pressure roots. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Set Filter FullBoundary
open PressureRows (Chart Eigen pressureX pressureY jetAt forward)
open Terminal.EntranceCell (Radius branch Spectral)
open scoped ContDiff Topology

theorem pressure_patch_at_actual_point {ε : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (MHD.CartesianEnergy.perturbedProblem ε ξ)} {i : Family}
    {κ H c : ℝ} (hSpec : Radius i κ H) (he : 0 < ε)
    (p : Divergence.Point) (hp : p ∈ u.dom) (ht : 0 < clock p)
    (hs : ContDiffAt ℝ ∞ u.sol p)
    (hd : 0 < pressureX (branch i ε).ℓ (jetAt u.sol p))
    (hroom : dist (PressureRows.input (branch i ε).ℓ (jetAt u.sol p)) (rest,0) < 2*κ) :
    ∃ φ : Divergence.Scalar, let q := Chart.mk u.sol φ (branch i ε)
      let z := forward u.sol (branch i ε).ℓ c p
      q.Patch c p ∧ PressureWord.Smooth q z ∧ q.graph z = p := by
  let e := branch i ε
  let z := forward u.sol e.ℓ c p
  have hSol : ∀ᶠ x in 𝓝 p, Divergence.SolvesAt u.sol x := by
    filter_upwards [u.nhds_of_pos hp ht,
      (isOpen_lt continuous_const (Cartesian.time 2).continuous).mem_nhds ht] with x hx hxt
    refine ⟨u.safe hx,?_⟩
    rw [MHD.residual_split]
    exact u.solves x hx hxt
  have hReg : ∀ᶠ v in 𝓝 (PressureRows.input e.ℓ (jetAt u.sol p)), e.Regular v := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hroom)] with v hv
    exact ((hSpec.spectral (Metric.mem_ball.mp hv).le).scale he).regular
  obtain ⟨φ,hPatch,hφ⟩ := Chart.patch_of_smooth (n := ∞) e c (by decide) hs hSol hd hReg
  let q := Chart.mk u.sol φ e
  have hArgs : q.args z = PressureRows.input e.ℓ (jetAt u.sol p) :=
    hPatch.args_eq (hs.differentiableAt (by simp)) hd.ne'
  have hSpectral : Spectral e (q.args z) := by
    rw [hArgs]
    exact (hSpec.spectral hroom.le).scale he
  exact ⟨φ,hPatch,⟨hPatch.valid,hPatch.center.symm ▸ hs,hφ,hSpectral.speed,hSpectral.vector⟩,
    hPatch.center⟩

/-- One closed physical fibre of the restarted slab. Coverage and the
two strict walls are retained along with the old, open-interval inverse
statement. They are needed to glue the germs on the edges of the slab. -/
structure PressureFibre (D : Set Divergence.Point) (U : Divergence.Field) (e : Eigen)
    (c l r v : ℝ) (p : ℝ → Divergence.Point) (z : Divergence.Point) : Prop where
  live : ∀ x ∈ Icc l r, p x ∈ D ∧ 0 < clock (p x) ∧ ContDiffAt ℝ ∞ U (p x)
  lower : e.ℓ (U (p l)) < v
  upper : v < e.ℓ (U (p r))
  roots : ∃! x, x ∈ Ioo l r ∧ e.ℓ (U (p x)) = v
  charts : ∀ x ∈ Ioo l r, e.ℓ (U (p x)) = v →
    ∃ φ : Divergence.Scalar, let q := Chart.mk U φ e
      q.Patch c (p x) ∧ PressureWord.Smooth q z ∧ q.graph z = p x

/-- One uniform time for smooth local charts at all interior
pressure labels of the restarted window. The ambient solution
and the pressure branch are the same as on the old cut. -/
theorem uniform_attached_pressure_fibre :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I : Type} {ε : ℝ} {ξ : PressureEnergy.Space → State}
      (u : Development (MHD.CartesianEnergy.perturbedProblem ε ξ)) (hu : Greatest u)
      (E d : ℝ) (hE : 0 ≤ E) (hd : 0 < d)
      (R T : I → Space → ℝ) (g : I → Datum),
      (∀ i, AttachDatum (Cauchy.initial ε (MHD.CartesianEnergy.asDatum ξ)) u
        (Metric.closedBall rest ρ) E d (R i) (T i) (g i)) →
      ∀ (j : Family) (κ H γ δ L U C : ℝ), Radius j κ H → 0 < ε →
      0 < γ → 0 < δ → 0 ≤ C →
      ∃ τ > 0, ∀ (i : I) (a s k : ℝ) (y : FullAtlas.Y 2) (l r A B c : ℝ),
        0 < k → k ≤ C →
        OldRestartBracket u.sol (R i) (T i) (branch j ε).ℓ a s k (normalPoint 0 y) l r A B d δ γ →
        Icc l r ⊆ Ioo L U →
        (∀ x ∈ Icc l r,
          let p₀ := event (a+s*k) (normalPoint x y)
          γ ≤ pressureX (branch j ε).ℓ (jetAt u.sol p₀) ∧
          dist (u.sol p₀) rest ≤ κ ∧
          ‖pressureY (branch j ε).ℓ (jetAt u.sol p₀)‖ ≤ κ*pressureX (branch j ε).ℓ (jetAt u.sol p₀)) →
        ∀ h ∈ Ioc 0 τ, ∀ v ∈ Icc A B,
          let t := a+(s+h)*k
          let p := fun x => event t (normalPoint x y)
          PressureFibre u.dom u.sol (branch j ε) c l r v p (event t (normalPoint (v-c) y)) := by
  obtain ⟨ρ,hρ,hBall,hFam⟩ := uniform_attached_restart_good
  refine ⟨ρ,hρ,hBall,?_⟩
  intro I ε ξ u hu E d hE hd R T g hDat j κ H γ δ L U C hSpec he hγ hδ hC
  let e := branch j ε
  obtain ⟨τ₀,hτ₀,hGood⟩ := hFam u hu E d hE hd R T g hDat e κ γ δ L U hSpec.pos hγ hδ
  let τ := τ₀/(C+1)
  have hC1 : 0 < C+1 := by linarith only [hC]
  have hτ : 0 < τ := div_pos hτ₀ hC1
  refine ⟨τ,hτ,?_⟩
  intro i a s k y l r A B c hk hkC hb hRange hEntry h hh v hv t p
  have hd' : h*k ∈ Ioc 0 τ₀ := by
    refine ⟨mul_pos hh.1 hk,?_⟩
    have h := (le_div_iff₀ hC1).mp hh.2
    have h' := mul_le_mul_of_nonneg_left hkC hh.1.le
    nlinarith only [h,h',hh.1]
  let P := fun x => e.ℓ (u.sol (p x))
  have hAll (x : ℝ) (hx : x ∈ Icc l r) :
      (p x ∈ u.dom ∧ 0 < clock (p x) ∧ Cartesian.longitudinal 2 (p x) ∈ Ioo L U ∧
         0 < pressureX e.ℓ (jetAt u.sol (p x)) ∧
         dist (PressureRows.input e.ℓ (jetAt u.sol (p x))) (rest,0) < 2*κ) ∧
      ContDiffAt ℝ ∞ u.sol (p x) ∧ γ/2 ≤ pressureX e.ℓ (jetAt u.sol (p x)) ∧
      |P x - pressureOnLine u.sol e.ℓ (a+s*k) (normalPoint 0 y) x| ≤ δ/2 := by
    obtain ⟨hR,hT⟩ := hb.flat x hx
    rw [normalPoint_pressureLine] at hR hT
    have ⟨hX,hU,hY⟩ := hEntry x hx
    have hData := hGood i (normalPoint x y) (h*k) hT hd' (hRange hx)
    dsimp only at hData
    have htime : h*k+R i (normalPoint x y) = t := by rw [hR]; dsimp [t]; ring
    rw [htime,hR] at hData
    simpa only [P,p,pressureOnLine,normalPoint_pressureLine] using hData hX hU hY
  have hDf (x : ℝ) (hx : x ∈ Icc l r) :
      HasDerivAt P (pressureX e.ℓ (jetAt u.sol (p x))) x := by
    have hl : HasDerivAt p PressureRows.db x := by
      have hh : p = fun x => event t (normalPoint 0 y)+x • PressureRows.db :=
        funext (fun x => section_event_normal_shift t x y)
      rw [hh]
      simpa only [one_smul,zero_add] using
        ((hasDerivAt_const x (event t (normalPoint 0 y))).add
          ((hasDerivAt_id' x).smul_const PressureRows.db))
    exact e.ℓ.hasFDerivAt.comp_hasDerivAt x
      (((hAll x hx).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hl)
  have hPL : P l < v := by
    have h := (abs_le.mp (hAll l (left_mem_Icc.mpr hb.width.le)).2.2.2).2
    linarith only [h,hb.leftRoom,hv.1,hδ]
  have hPR : v < P r := by
    have h := (abs_le.mp (hAll r (right_mem_Icc.mpr hb.width.le)).2.2.2).1
    linarith only [h,hb.rightRoom,hv.2,hδ]
  have hcont : ContinuousOn P (Icc l r) := fun x hx =>
    (hDf x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn P (Icc l r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc l r) hcont ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hDf x (Ioo_subset_Icc_self hx)).deriv]
    exact (hAll x (Ioo_subset_Icc_self hx)).1.2.2.2.1
  obtain ⟨x,hx,hval⟩ := intermediate_value_Icc hb.width.le hcont ⟨hPL.le,hPR.le⟩
  have hx' : x ∈ Ioo l r := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
    · intro h; rw [h, hval] at hPL; exact (lt_irrefl _) hPL
    · intro h; rw [← h,hval] at hPR; exact (lt_irrefl _) hPR
  refine ⟨fun w hw => ⟨(hAll w hw).1.1,(hAll w hw).1.2.1,(hAll w hw).2.1⟩,hPL,hPR,
    ⟨x,⟨hx',hval⟩,fun w hw => hmono.injOn (Ioo_subset_Icc_self hw.1) hx (hw.2.trans hval.symm)⟩,?_⟩
  intro w hw hroot
  obtain ⟨⟨hd,ht,_,hpos,hroom⟩,hs,_,_⟩ := hAll w (Ioo_subset_Icc_self hw)
  obtain ⟨φ,hPatch,hs',hcenter⟩ := pressure_patch_at_actual_point (c := c) hSpec he (p w) hd ht hs hpos hroom
  have hfwd : forward u.sol e.ℓ c (p w) = event t (normalPoint (v-c) y) := by
    unfold forward
    rw [hroot,show PressureRows.label (p w) = w by
      change PressureRows.label (event t (normalPoint w y)) = w
      rw [event_normalPoint]; exact FullAtlas.long_event _ _ _]
    change event t (normalPoint w y)+(v-c-w) • PressureRows.db = _
    rw [section_event_normal_shift t w y,section_event_normal_shift t (v-c) y,
      add_assoc,← add_smul]
    congr 2
    ring
  exact ⟨φ,hPatch,hfwd ▸ hs',hfwd ▸ hcenter⟩

/-- The original open-bracket interface, obtained by forgetting the physical walls. -/
theorem uniform_attached_pressure_patch :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I : Type} {ε : ℝ} {ξ : PressureEnergy.Space → State}
      (u : Development (MHD.CartesianEnergy.perturbedProblem ε ξ)) (hu : Greatest u)
      (E d : ℝ) (hE : 0 ≤ E) (hd : 0 < d)
      (R T : I → Space → ℝ) (g : I → Datum),
      (∀ i, AttachDatum (Cauchy.initial ε (MHD.CartesianEnergy.asDatum ξ)) u
        (Metric.closedBall rest ρ) E d (R i) (T i) (g i)) →
      ∀ (j : Family) (κ H γ δ L U C : ℝ), Radius j κ H → 0 < ε →
      0 < γ → 0 < δ → 0 ≤ C →
      ∃ τ > 0, ∀ (i : I) (a s k : ℝ) (y : FullAtlas.Y 2) (l r A B c : ℝ),
        0 < k → k ≤ C →
        OldRestartBracket u.sol (R i) (T i) (branch j ε).ℓ a s k (normalPoint 0 y) l r A B d δ γ →
        Icc l r ⊆ Ioo L U →
        (∀ x ∈ Icc l r,
          let p₀ := event (a+s*k) (normalPoint x y)
          γ ≤ pressureX (branch j ε).ℓ (jetAt u.sol p₀) ∧
          dist (u.sol p₀) rest ≤ κ ∧
          ‖pressureY (branch j ε).ℓ (jetAt u.sol p₀)‖ ≤ κ*pressureX (branch j ε).ℓ (jetAt u.sol p₀)) →
        ∀ h ∈ Ioc 0 τ, ∀ v ∈ Icc A B,
          let t := a+(s+h)*k
          let p := fun x => event t (normalPoint x y)
          (∃! x, x ∈ Ioo l r ∧ (branch j ε).ℓ (u.sol (p x)) = v) ∧
          ∀ x ∈ Ioo l r, (branch j ε).ℓ (u.sol (p x)) = v →
            ∃ φ : Divergence.Scalar,
              let q := Chart.mk u.sol φ (branch j ε)
              let z := event t (normalPoint (v-c) y)
              q.Patch c (p x) ∧ PressureWord.Smooth q z ∧ q.graph z = p x := by
  obtain ⟨ρ,hρ,hBall,restart⟩ := uniform_attached_pressure_fibre
  refine ⟨ρ,hρ,hBall,?_⟩
  intro I ε ξ u hu E d hE hd R T g hDat j κ H γ δ L U C hSpec he hγ hδ hC
  obtain ⟨τ,hτ,h⟩ := restart u hu E d hE hd R T g hDat j κ H γ δ L U C hSpec he hγ hδ hC
  refine ⟨τ,hτ,?_⟩
  intro i a s k y l r A B c hk hkC hb hRange hEntry w hw v hv
  have fibre := h i a s k y l r A B c hk hkC hb hRange hEntry w hw v hv
  exact ⟨fibre.roots,fibre.charts⟩

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.pressure_patch_at_actual_point
#print axioms MHDFourCusp.MHD.GraphVector.uniform_attached_pressure_patch
#print axioms MHDFourCusp.MHD.GraphVector.uniform_attached_pressure_fibre

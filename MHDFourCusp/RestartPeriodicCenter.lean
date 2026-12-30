import MHDFourCusp.PressureRestartPositionLimit
import MHDFourCusp.RestartBandPeriod
import MHDFourCusp.RestartTimePaste

/-! Extend the limiting position continuously across transverse seams.
Clamp the longitudinal label before taking the limit, then use the exact
periodicity of every earlier physical pressure graph. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Set Filter Topology MHD ClockVariation
open PressureEnergy (Box event)
open PressureRows (label)
open Divergence (Point Scalar)
open scoped Topology

def clampedSection (B : Box) (s : ℝ) (p : Point) : Point :=
  FullAtlas.event s (max (B.lo 0) (min (B.hi 0) (label p))) (FullAtlas.transverse p)

theorem clampedSection_continuous (B : Box) (s : ℝ) : Continuous (clampedSection B s) := by
  unfold clampedSection FullAtlas.event
  exact (continuous_const.add ((continuous_const.max (continuous_const.min label.continuous)).smul
    continuous_const)).add (FullAtlas.continuous_liftY.comp FullAtlas.continuous_transverse)

theorem clampedSection_at {B : Box} (s t : ℝ) {z : PressureEnergy.Space}
    (hz : z ∈ Icc B.lo B.hi) : clampedSection B s (event t z) = event s z := by
  have hl := hz.1 0
  have hr := hz.2 0
  rw [clampedSection,space_event t,space_event s,FullAtlas.transverse_event,
    show label (FullAtlas.event t (z 0) (fun j => z j.succ)) = z 0 from FullAtlas.long_event _ _ _,
    min_eq_right hr,max_eq_right hl]

theorem clampedSection_shift {ε τ δ : ℝ} (hd : 0 < δ) (s : ℝ) (j : Fin 2) (p : Point) :
    clampedSection (box ε τ hd) s (p+(box ε τ hd).shift j) =
      clampedSection (box ε τ hd) s p+(box ε τ hd).shift j := by
  rw [box_shift]
  generalize h : (2*Real.pi : ℝ) = P
  have hl : label (P • PressureEnergy.vec (.y j)) = 0 := by
    change label (P • PressureRows.dy j) = 0
    rw [map_smul,PressureRows.label_y,smul_zero]
  rw [clampedSection,clampedSection,map_add,hl,add_zero]
  ext k
  cases k with
  | none => simp [FullAtlas.event,FullAtlas.liftY,PressureEnergy.vec,Cartesian.e]
  | some k =>
    refine Fin.cases ?_ (fun a => ?_) k
    · simp [FullAtlas.event,FullAtlas.liftY,PressureEnergy.vec,Cartesian.e]
    · simp [FullAtlas.event,FullAtlas.liftY,PressureEnergy.vec,Cartesian.e,FullAtlas.transverse]

theorem periodic_center {ε τ δ b : ℝ} (hd : 0 < δ) {g : PressureRows.Chart}
    (hb : (box ε τ hd).start < b)
    (hPer : ∀ j, Function.Periodic g.Φ ((box ε τ hd).shift j))
    (hSm : ∀ s ∈ Ioo (box ε τ hd).start b, ∀ z ∈ Icc (box ε τ hd).lo (box ε τ hd).hi,
      ContinuousAt g.Φ (event s z))
    {X : MHD.PressureWord.Top.Cell (box ε τ hd) → ℝ}
    (hX : TendstoUniformly (fun (s : ℝ) (z : MHD.PressureWord.Top.Cell (box ε τ hd)) => g.Φ (event s z))
      X (𝓝[<] b)) :
    let B := box ε τ hd
    ∃ Xg : Scalar, Continuous Xg ∧ (∀ j, Function.Periodic Xg (B.shift j)) ∧
      (∀ (t : ℝ) (z : MHD.PressureWord.Top.Cell B), Xg (event t z) = X z) ∧
      TendstoUniformly (fun s p => g.Φ (clampedSection B s p)) Xg (𝓝[<] b) := by
  intro B
  let F (s : ℝ) (p : Point) : ℝ := g.Φ (clampedSection B s p)
  have hF (s : ℝ) (j : Fin 2) : Function.Periodic (F s) (B.shift j) := by
    intro p
    change g.Φ (clampedSection B s (p+B.shift j)) = g.Φ (clampedSection B s p)
    rw [clampedSection_shift hd, hPer j _]
  have hReduce (p : Point) : ∃ z : MHD.PressureWord.Top.Cell B, ∀ s, F s p = g.Φ (event s z) := by
    let P (p : Point) := ∃ z : MHD.PressureWord.Top.Cell B, ∀ s, F s p = g.Φ (event s z)
    have hP (j : Fin 2) : Function.Periodic P ((2*Real.pi) • Cartesian.e (some j.succ)) := by
      intro p
      have hshift : B.shift j = (2*Real.pi) • Cartesian.e (some j.succ) := box_shift ε τ hd j
      rw [← hshift]
      simp only [P,hF _ j _]
    rw [← FullAtlas.event_coordinates p]
    apply CollarRoof.all_transverse_of_periodic (F := P) (show 0 < 2*Real.pi by positivity) hP
    intro y hy
    let l := max (B.lo 0) (min (B.hi 0) (Cartesian.longitudinal 2 p))
    let z : PressureEnergy.Space := Fin.cases l y
    have hz : z ∈ Icc B.lo B.hi := by
      constructor
      · intro k
        refine Fin.cases (le_max_left _ _) (fun j => ?_) k
        exact (hy j).1
      · intro k
        refine Fin.cases (max_le (B.sides 0) (min_le_left _ _)) (fun j => ?_) k
        exact (hy j).2
    refine ⟨⟨z,hz⟩,fun s => ?_⟩
    simp only [F,clampedSection,space_event,FullAtlas.transverse_event,
      show label (FullAtlas.event (Cartesian.time 2 p) (Cartesian.longitudinal 2 p) y) =
        Cartesian.longitudinal 2 p from FullAtlas.long_event _ _ _,z,Fin.cases_zero,Fin.cases_succ] <;> rfl
  let G : Scalar := fun p => limUnder (𝓝[<] b) (fun s => F s p)
  have hG (p : Point) {z : MHD.PressureWord.Top.Cell B} (hz : ∀ s, F s p = g.Φ (event s z)) : G p = X z := by
    exact ((hX.tendsto_at z).congr (fun s => (hz s).symm)).limUnder_eq
  have hUniform : TendstoUniformly F G (𝓝[<] b) := by
    rw [Metric.tendstoUniformly_iff] at hX ⊢
    intro η hη
    filter_upwards [hX η hη] with s hs p
    obtain ⟨z,hz⟩ := hReduce p
    rw [hG p hz,hz]
    exact hs z
  have hPG (j : Fin 2) : Function.Periodic G (B.shift j) := by
    intro p
    unfold G
    congr 1
    funext s
    exact hF s j p
  have hCF (s : ℝ) (hs : s ∈ Ioo B.start b) : Continuous (F s) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let P (p : Point) := ContinuousAt (F s) p
    have hP (j : Fin 2) : Function.Periodic P ((2*Real.pi) • Cartesian.e (some j.succ)) := by
      intro p
      have hshift : B.shift j = (2*Real.pi) • Cartesian.e (some j.succ) := box_shift ε τ hd j
      rw [← hshift]
      have heq : (F s) ∘ Homeomorph.addRight (B.shift j) = F s := funext (hF s j)
      change ContinuousAt (F s) (p+B.shift j) = ContinuousAt (F s) p
      exact propext (((Homeomorph.addRight (B.shift j)).comp_continuousAt_iff' (F s) p).symm.trans
        (by rw [heq]))
    rw [← FullAtlas.event_coordinates p]
    apply CollarRoof.all_transverse_of_periodic (F := P) (show 0 < 2*Real.pi by positivity) hP
    intro y hy
    let l := max (B.lo 0) (min (B.hi 0) (Cartesian.longitudinal 2 p))
    let z : PressureEnergy.Space := Fin.cases l y
    have hz : z ∈ Icc B.lo B.hi := by
      constructor
      · intro k
        refine Fin.cases (le_max_left _ _) (fun j => ?_) k
        exact (hy j).1
      · intro k
        refine Fin.cases (max_le (B.sides 0) (min_le_left _ _)) (fun j => ?_) k
        exact (hy j).2
    have hh : clampedSection B s (FullAtlas.event (Cartesian.time 2 p) (Cartesian.longitudinal 2 p) y) =
        event s z := by
      simp only [clampedSection,space_event,FullAtlas.transverse_event,
        show label (FullAtlas.event (Cartesian.time 2 p) (Cartesian.longitudinal 2 p) y) =
          Cartesian.longitudinal 2 p from FullAtlas.long_event _ _ _,z,Fin.cases_zero,Fin.cases_succ] <;> rfl
    have hC := hSm s hs z hz
    rw [← hh] at hC
    exact hC.comp (f := clampedSection B s) (clampedSection_continuous B s).continuousAt
  refine ⟨G,hUniform.continuous ?_,hPG,fun t z => hG _ (fun s => ?_),hUniform⟩
  · filter_upwards [Ioo_mem_nhdsLT hb] with s hs
    exact hCF s hs
  · exact congrArg g.Φ (clampedSection_at s t z.property)

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.periodic_center

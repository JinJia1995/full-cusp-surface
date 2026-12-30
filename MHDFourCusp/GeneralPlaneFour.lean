import MHDFourCusp.GeneralPlaneShape
import MHDFourCusp.GeneralTerminalJet
import MHDFourCusp.GeneralPlaneWindow

/-!
# Four physical plane cusps with a uniform small-amplitude threshold

The comparison constants, strip width and power bounds precede the
choice of parameter. A single graph and field realize all four limits.
Every terminal point lies on the actual top of that graph. Its
singularity follows from the nonzero derivative residue.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Interaction
open PlaneRays (Background X)
open Regional (Attained)
open PlaneEndpoint (Singular)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D A s : ℝ}

theorem four_plane (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D*17 < A) (ht : 4*A < s) :
    ∃ L > (0:ℝ), ∃ K : Set State, IsCompact K ∧ K ⊆ zone ∧
    ∃ E > (0:ℝ), ∀ δ > (0:ℝ), ∃ r₀ > (0:ℝ), ∃ C > (0:ℝ),
      ∀ r > (0:ℝ), r ≤ r₀ → ∀ W > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p,
      ∃ R U t y x, FourPlane (b p) (φ p) (timingData (hb p) (hm p))
        A s W L E δ r C ε K R U t y x := by
  obtain ⟨L,hL,K,hK,hz,reach⟩ := joint_contact hb hc hm hf hd hs ha ht
  obtain ⟨E,hE,B,_,rates⟩ := terminal_rays hb hc hm hf hd hs ha ht hL.le
  have hA : D < A := by linarith only [hd,ha]
  have h₀ : 0 ≤ s := by linarith only [hd,hA,ht]
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  refine ⟨L,hL,K,hK,hz,E,hE,?_⟩
  intro δ hδ
  obtain ⟨ρ,hρ,C,hC,last⟩ := compact_endpoint hb hc hm hf hd hs hA.le hE.le hδ
  refine ⟨min ρ (A-D),lt_min hρ (sub_pos.mpr hA),C,hC,?_⟩
  intro r hr hsmall W hW
  have narrow := (le_min_iff.mp hsmall).2
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), C*ε < W :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa using hW)
  filter_upwards [reach δ hδ (2*W) (by positivity),rates,last r hr (le_min_iff.mp hsmall).1,
    comparison_windows hb hc hm hf hs hA.le hE.le hδ hr,
    small.filter_mono nhdsWithin_le_nhds] with ε take rate endpt window hε p
  obtain ⟨R,U,t,patch,bg,cap,principal'⟩ := take p
  let d := timingData (hb p) (hm p)
  have impact (i) : ∃ y x, PlaneCusp (d i) i (b p) E δ r (genuine i (background (b p))) ε
      (t i) C (Icc (-A) A) (principal (d i) δ ε (t i) A) U (X U i) y x := by
    obtain ⟨late,time,_,arrive,more⟩ := principal' i
    obtain ⟨w,left,band,inside,_⟩ := window i p
    have center : |(d i).a₀| ≤ D := label_bound hs hm p i
    exact plane_rectangle (B := B) (d := d i) hK ho bg h₀ late time
      (by linarith only [center,narrow]) arrive more (rate p R U patch cap i) left band inside
      (endpt i p)
  choose y x cusp using impact
  have avoid : Separated U A t x := by
    apply separated (fun i => (d i).time ε - δ) bg
      (fun i => (principal' i).2.1.1) (fun i => (principal' i).2.2.2.1)
    intro i H hh hi
    obtain ⟨w,left,band,_,test⟩ := window i p
    exact (cusp i).separation left band (test _ _) hh hi
  refine ⟨R,U,t,y,x,patch,bg,cap,?_,avoid⟩
  intro i
  obtain ⟨late,time,wall,arrive,_⟩ := principal' i
  obtain ⟨cost,shift,sing⟩ := (cusp i).location
  have ex : |x i-(d i).position ε| ≤ W :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (cost.trans hε.le)
  have room (z) (hz : |z-x i| ≤ W) : t i ≤ R z := by
    apply wall
    exact (abs_sub_le _ (x i) _).trans ((add_le_add hz ex).trans_eq (two_mul W).symm)
  have top := top_of_singular patch (h₀.trans (late.trans time.1.le))
    (room _ (by rw [sub_self,abs_zero]; exact hW.le)) sing
  have early : t i < (d i).time ε + δ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := cusp i
    exact h.early
  exact ⟨late,⟨time.1,early⟩,room,top,arrive,cost,shift,sing,cusp i⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.four_plane

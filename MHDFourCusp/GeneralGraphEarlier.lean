import MHDFourCusp.GeneralGraphMarch
import MHDFourCusp.GeneralProfileSpacing
import MHDFourCusp.GeneralPlateaus

/-!
# An actual plane solution past all four corrected early plateaus

The correcting graph is fixed by the common physical data before
solving any continuation step. Its spacing lower bound is verified
on every previously reached point using the actual jet expansion.
The argument does not require a strict ordering of the four times.
-/

set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Regional (Paths interpolate paths_small_constant interpolate_zero interpolate_one
  interpolate_le deriv_flat_of_tail)
open PlaneRays (X α)
open PlaneFlow (Below)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D A s : ℝ}

theorem reached_plateaus (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D*17 < A) (ht : 4*A < s) :
    let d := fun p i => timingData (hb p) (hm p) i
    ∃ η > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p, ∃ R,
      PlaneRoof.Graph (fun i => (d p i).time ε - δ) (fun i => (d p i).position ε)
        (η/2/ε) ((2/η)/ε) (η/4/2/ε) R ∧
      Cauchy.Admissible (fun x _ => R x) ∧ Reached (b p) (φ p) ε R ∧
      ∀ T U, Patch (b p) (φ p) ε T U → ∀ z, Below T z → s ≤ z.1 → z.1 ≤ R z.2 →
        ∀ i, |α U i z| ≤ A → z.1 ≤ (d p i).time ε - δ ∧
          min 1 (η*δ/2) * ε ≤ Bootstrap.J (X U) (α U) i z := by
  intro d
  have ha' : D ≤ A := by linarith only [hd,ha]
  obtain ⟨η,hη,plateaus⟩ := four_plateaus hb hc hs hm hf
    (S := Icc (-A) A) isCompact_Icc (convex_Icc _ _)
      (Icc_subset_Icc (neg_le_neg ha') ha')
  refine ⟨η,hη,?_⟩
  intro δ hδ
  have hj := fun p => (hm p).profile
  have hl : 0 ≤ 2/η := by positivity
  obtain ⟨E,hE,accuracy⟩ := profile_estimates hb hc hm hf hd hs ha ht hl
  have step := graph_gain hb hc hj hf hd hs ha ht hl
  have start := graph_start hb hj hf hs
  filter_upwards [plateaus E δ hE.le hδ,accuracy,step,start,self_mem_nhdsWithin]
    with ε roof acc gain init he
  have he' : 0 < ε := he
  intro p
  obtain ⟨R,hR,ad,exclude⟩ := roof p
  let m := min 1 (η*δ/2) * ε
  have positive : 0 < m := by unfold m; positivity
  have low (T U) (hu : Patch (b p) (φ p) ε T U) (z) (hz : Below T z)
      (time : s ≤ z.1) (cap : z.1 ≤ R z.2) (i) (hi : |α U i z| ≤ A) :
      z.1 ≤ (d p i).time ε - δ ∧ m ≤ Bootstrap.J (X U) (α U) i z := by
    obtain ⟨slope,htop,h₀,sol,smooth⟩ := hu
    have hv := acc p T U slope htop h₀ sol smooth z hz time
      (cap.trans (hR.bounds z.2).2) i hi
    exact exclude i _ _ _ _ (abs_le.mp hi) hz.1 cap hv.1 hv.2.2.2.2.1
  refine ⟨R,hR,ad,?_,low⟩
  obtain ⟨r,hr,U,hU⟩ := init p
  obtain ⟨B,tail⟩ := hR.tail
  have hpos (x) : 0 < R x := (show 0 < η/2/ε by positivity).trans_le (hR.bounds x).1
  obtain ⟨u,hu,leR,H,M,hH,hM,path⟩ := paths_small_constant hR.smooth hR.slope
    (deriv_flat_of_tail tail) hpos hr
  let F := interpolate (fun _ => u) R
  have hstart : Reached (b p) (φ p) ε (F 0) := by
    unfold F
    rw [interpolate_zero]
    exact ⟨_,U,hU,fun _ => hu.2⟩
  obtain ⟨ρ,hρ,bump⟩ := gain p F (B+1) H M m hH.le positive path
  have endp : Reached (b p) (φ p) ε (F 1) := by
    refine advance path hM hρ hstart ?_
    rintro y hy ⟨T,V,hV,hv⟩
    have sub (x) : F y x ≤ R x := interpolate_le leR hy.2 x
    have cap (x) := (sub x).trans (hR.bounds x).2
    obtain ⟨W,hW,_⟩ := bump y hy cap T V hV hv
      (fun x late i hi => (low T V hV _ ⟨(path.positive y hy x).le,hv x⟩ late (sub x) i hi).2)
    exact ⟨W,hW⟩
  rwa [show F 1 = R from interpolate_one _ _] at endp

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.reached_plateaus

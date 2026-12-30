import MHDFourCusp.GeneralGraphMarch

/-!
# Reaching a graph from bounds on its open past

The last interpolation step may land exactly at parameter one.
The initial constant is strictly below the infimum of the target,
so the spacing estimate is only used on the strict subgraph.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7600
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Regional (Paths interpolate interpolate_zero interpolate_one paths_small_constant
  paths_from_constant deriv_flat_of_tail)
open PlaneFlow (Slope Below)
open PlaneRays (X α)
open scoped ContDiff

variable {b ε d M D A s L : ℝ} {φ : ℝ → State} {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ}

theorem advance_open {H : ℝ} (path : Paths F D H M) (hm : 0 < M) (hd : 0 < d)
    (h₀ : Reached b φ ε (F 0))
    (step : ∀ t ∈ Ico (0:ℝ) 1, Reached b φ ε (F t) →
      ∃ V, Patch b φ ε (fun x => F t x+d) V) : Reached b φ ε (F 1) := by
  refine finite_steps (fun t => Reached b φ ε (F t)) (div_pos (half_pos hd) hm) h₀ ?_
  intro t ht live u hu small
  rcases ht.2.eq_or_lt with e|lt
  · rwa [le_antisymm hu.2 (e ▸ hu.1),← e]
  obtain ⟨V,hv⟩ := step t ⟨ht.1,lt⟩ live
  refine ⟨_,V,hv,?_⟩
  intro x
  have le := path.growth t ht u ⟨ht.1.trans hu.1,hu.2⟩ hu.1 x
  exact sub_lt_iff_lt_add'.mp (le.trans_lt (((le_div_iff₀' hm).mp small).trans_lt
    (half_lt_self hd)))

def March (b : ℝ) (φ : ℝ → State) (ε A s L : ℝ) : Prop :=
  ∀ F D H M m, 0 ≤ H → 0 < m → Paths F D H M →
    ∃ d > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, (∀ x, F t x ≤ L/ε) →
    ∀ P U, Patch b φ ε P U → (∀ x, F t x < P x) →
    (∀ x, s ≤ F t x → ∀ i, |α U i (F t x,x)| ≤ A →
      m ≤ Bootstrap.J (X U) (α U) i (F t x,x)) →
    ∃ V, Patch b φ ε (fun x => F t x + d) V ∧
      ∀ z : PlaneFlow.Point, z.1 ≤ F t z.2 → V =ᶠ[𝓝 z] U

theorem March.reach (gain : March b φ ε A s L)
    (start : ∃ r > (0:ℝ), ∃ U, Patch b φ ε (fun _ => r) U)
    (smooth : ContDiff ℝ ∞ G) (slope : Slope G) (pos : ∀ x, 0 < G x)
    (tail : ∃ D c, ∀ x, D ≤ |x| → G x = c) (capG : ∀ x, G x ≤ L/ε)
    (low : ∃ m > (0:ℝ), ∀ P V, Patch b φ ε P V → ∀ z, Below P z → s ≤ z.1 →
      z.1 < G z.2 → ∀ i, |α V i z| ≤ A → m ≤ Bootstrap.J (X V) (α V) i z) :
    Reached b φ ε G := by
  obtain ⟨r,hr,U,hu⟩ := start
  obtain ⟨m,hm,fee⟩ := low
  obtain ⟨D,c,flat⟩ := tail
  have van := deriv_flat_of_tail flat
  obtain ⟨v,hv,hmin,_⟩ := paths_small_constant smooth slope van pos hr
  have less (x) := (half_lt_self hv.1).trans_le (hmin x)
  obtain ⟨H,M,hH,hM,path⟩ := paths_from_constant smooth slope van (half_pos hv.1)
    (fun x => (less x).le)
  let F := interpolate (fun _ => v/2) G
  have zero : Reached b φ ε (F 0) := by
    unfold F
    rw [interpolate_zero]
    exact ⟨_,U,hu,fun _ => (half_lt_self hv.1).trans hv.2⟩
  obtain ⟨d,hd,grow⟩ := gain F (D+1) H M m hH.le hm path
  have last : Reached b φ ε (F 1) := by
    refine advance_open path hM hd zero ?_
    rintro t ht ⟨P,V,hp,above⟩
    have sub (x) : F t x < G x := by
      have lt := mul_lt_mul_of_pos_right ht.2 (sub_pos.mpr (less x))
      unfold F interpolate
      linarith only [lt]
    have seg := Ico_subset_Icc_self ht
    obtain ⟨W,hw,_⟩ := grow t seg (fun x => (sub x).le.trans (capG x)) P V hp above
      (fun x late i hi => fee P V hp _ ⟨(path.positive t seg x).le,above x⟩ late (sub x) i hi)
    exact ⟨W,hw⟩
  rwa [show F 1 = G from interpolate_one _ _] at last

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.advance_open
#print axioms MHDFourCusp.MHD.General.March.reach

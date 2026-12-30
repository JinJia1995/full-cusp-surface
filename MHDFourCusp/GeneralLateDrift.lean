import MHDFourCusp.GeneralRegional
import MHDFourCusp.GeneralJetLinear
import MHDFourCusp.LabelDrift

/-!
# Time drift and the foreign contribution at the separation section

The comparison site is constructed on the given ray using the
long-time estimate at each actual physical point. It simultaneously
bounds the drift of the amplitude, the drift of the spacing rate,
and the foreign part of that rate at the lower end of the ray.
-/

set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Triple
open Mixed (Parameters Site Drift pt time Bounds)
open PlaneRays (X α event Background Entrance Profile)
open PlaneEquations (Field Scalar amplitude pulled)
open PlaneFlow (Below)
open Interaction (spacing)
open scoped ContDiff

def mainRate (i : Family) (U : Field) (x : Scalar) : Scalar :=
  fun z => genuine i (pulled U x z) * amplitude i U x z

theorem site_control (c : Parameters) (hn : c.N = 2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : Site c, s.p = 3 →
      Drift c.i s.U s.X s.a s.r s.t s.ε D ∧
      ‖lift (0,1) (time s.J) (s.r,s.a) - lift (0,1) (Mixed.main s) (s.r,s.a)‖ ≤ D*s.ε^3 := by
  obtain ⟨B,hB,drift⟩ := Mixed.drift c hn
  obtain ⟨C,hC,cost⟩ := (Mixed.cell c (q := 2) (m := 0) (by omega)).drift.1.bound
  refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
  intro s hp
  have hη : s.η = s.ε^3 := by rw [Site.η,hp]
  let y := s.move (left_mem_Icc.mpr (s.here.1.trans s.here.2))
  have hj : ContDiffAt ℝ ∞ (time y.J) (pt y) := (y.smooth_J.deriv (1,0)).here
  have hv : ‖lift (0,1) (Mixed.tail y) (pt y)‖ ≤ C*y.η :=
    label_le fun k hk => (cost y k hk).bound 0 le_rfl
  have he : Mixed.tail y = fun z => time y.J z - Mixed.main y z := rfl
  rw [he,lift_sub _ hj y.main_smooth.here] at hv
  refine ⟨(drift s hp.ge).mono s.pos.le (le_max_left _ _),?_⟩
  rw [← hη]
  exact hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) s.η_nonneg)

theorem late_drift {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R A τ δ L : ℝ} {K : Set State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0)
    (hk : IsCompact K) (hz : K ⊆ zone) (e : Entrance K τ A δ)
    (ha : R * Entry.radius δ 3 < A) (hl : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Background T U (b p) K → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε → ∀ i, |α U i z| ≤ A →
        let a := α U i z
        Drift i U (X U i) a τ z.1 ε D ∧
        ‖lift (0,1) (time (spacing (X U i))) (τ,a) -
          lift (0,1) (mainRate i U (X U i)) (τ,a)‖ ≤ D*ε^3 := by
  obtain ⟨M,hm,reg⟩ := regional_mixed hb hc h hf hr hs 2 (by decide : 2 ≤ 3) hk hz e ha hl
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  let cfg := fun i => Parameters.mk i 2 K M M L hk ho hm.le hm.le hl
  choose d hd control using fun i => site_control (cfg i) rfl
  refine ⟨∑ i, d i,Finset.sum_nonneg (fun i _ => hd i),?_⟩
  filter_upwards [reg,Ioo_mem_nhdsGT zero_lt_one] with ε hreg he
  intro p T U bg hp h₀ z hbelow hτ hL i hi
  let a := α U i z
  have sub : Icc τ z.1 ⊆ Icc 0 z.1 := Icc_subset_Icc_left e.time_pos.le
  have below (y) (hy : y ∈ Icc τ z.1) := bg.event_below i hbelow (sub hy)
  have tr (y) (hy : y ∈ Icc τ z.1) := ((bg.velocity i).on_ray hbelow (sub hy)).2
  have path (y) (hy : y ∈ Icc τ z.1) : Bounds i U (X U i) (y,a) 2 3 M ε := by
    have hh := hreg p T U bg hp h₀ _ (below y hy) hy.1 ((sub_le_sub_right hy.2 τ).trans hL)
    have hw := bg.own_label i hbelow (sub hy)
    have eq : Bootstrap.q (α U) i (event U i z y) = (y,a) := Prod.ext rfl hw
    rw [←eq]
    exact (hh.2.2.2 i (by rwa [hw])).2
  let s : Site (cfg i) := {
    U := U
    X := X U i
    b := b p
    a := a
    r := τ
    t := z.1
    y := z.1
    p := 3
    ε := ε
    pos := he.1
    small := he.2.le
    order := by decide
    length := hL
    here := right_mem_Icc.mpr hτ
    sol := fun y hy => bg.physical _ (below y hy)
    ray := fun y hy =>
      ⟨(tr y hy).smooth.of_le (by decide),(tr y hy).near.mono fun _ h => h.speed⟩
    smoothU := fun y hy => bg.smooth _ (below y hy)
    smoothX := fun y hy => (tr y hy).near.mono fun _ h => h.smooth
    state := fun y hy => bg.states _ (below y hy)
    prior := fun y hy => (path y hy).raw
    entry := (path τ (left_mem_Icc.mpr hτ)).next }
  have hD := Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
  obtain ⟨h₁,h₂⟩ := control i s rfl
  exact ⟨h₁.mono s.pos.le hD,h₂.trans (mul_le_mul_of_nonneg_right hD (pow_nonneg he.1.le 3))⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.late_drift

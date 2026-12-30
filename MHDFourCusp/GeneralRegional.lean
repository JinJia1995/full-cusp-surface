import MHDFourCusp.GeneralStrong
import MHDFourCusp.GeneralMixedShort

/-!
# Mixed a priori estimates for a compact family of plane data

The amplitude, background, profile, solution and upper graph may
all vary after choosing the constants and the smallness threshold.
No quantitative lower bound on the spacing enters the proof.
-/

set_option autoImplicit false
set_option maxHeartbeats 570000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Bootstrap StrongEstimate
open PlaneFlow (Below)
open PlaneRays (Background Entrance Profile X α event)
open Wall (spatial mhd)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R τ A δ L : ℝ} {K : Set State} {n : ℕ}

theorem regional_mixed (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0) (N : ℕ) (hn : 2 ≤ n)
    (hk : IsCompact K) (hz : K ⊆ zone) (e : Entrance K τ A δ)
    (ha : R * Entry.radius δ n < A) (hl : 0 ≤ L) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U, Background T U (b p) K →
      (∀ x, 0 < T x) → (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
      ‖U z - background (b p)‖ ≤ C*ε ∧
      (Exterior (α U) A z → ∀ j m, m ≤ N → |spatial mhd j m U z| ≤ C*ε^n) ∧
      (∀ i, 0 < J (X U) (α U) i z) ∧
      (∀ i, |α U i z| ≤ A →
        |amp U (X U) (α U) i z - ε*deriv (projection (b p) (φ p) i) (α U i z)| ≤ C*ε^2 ∧
        Mixed.Bounds i U (X U i) (q (α U) i z) N n C ε) := by
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  have hn' : 1 ≤ n := le_trans (by decide) hn
  obtain ⟨G,co⟩ := compact_coeff hk ho
  obtain ⟨I,hi,entry⟩ := slices_from_data hb hc h hf hr hs N hn' hk ho co e ha
  obtain ⟨D,hd,short⟩ := short_mixed hb hc h hf hs N hk ho e.time_pos
  let B := max 0 (baseline N I G L) + 1
  have hB : 0 < B := (le_max_left _ _).trans_lt (lt_add_one _)
  obtain ⟨H,r,_,est⟩ := close_slice hk hz co hi.le hl e.width e.pos (B := B)
    ((le_max_right _ _).trans_lt (lt_add_one _))
  obtain ⟨M,_,bound⟩ := Mixed.along N hk ho hB.le hd hl
  let C := max B (max (stateCost G I B L A δ) (max (I+H*L) M))
  have bounds : B ≤ C ∧ stateCost G I B L A δ ≤ C ∧ I+H*L ≤ C ∧ M ≤ C := by
    rw [← max_le_iff,← max_le_iff,← max_le_iff]
  obtain ⟨b₁,b₂,b₃,b₄⟩ := bounds
  refine ⟨C,hB.trans_le b₁,?_⟩
  filter_upwards [entry,short,est,Ioo_mem_nhdsGT zero_lt_one] with ε hin hshort hlong hε
  intro p T U bg hT h₀ z hbelow ht hL
  have good := hlong n hn (b p) (φ p) T U τ (hin p T U bg hT h₀)
  obtain ⟨hst,hu,hj,hv⟩ := good z hbelow ht hL
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right b₂ hε.1.le),?_,hj,?_⟩
  · intro ext j m hm
    exact (hst.outside ext j m hm).le.trans
      (mul_le_mul_of_nonneg_right b₁ (pow_nonneg hε.1.le _))
  intro i hi'
  refine ⟨(hv i hi').trans (mul_le_mul_of_nonneg_right b₃ (sq_nonneg _)),?_⟩
  have sub : Icc τ z.1 ⊆ Icc 0 z.1 := Icc_subset_Icc_left e.time_pos.le
  have prior (y) (hy : y ∈ Icc τ z.1) := (good _ (bg.event_below i hbelow (sub hy)) hy.1
      ((sub_le_sub_right hy.2 τ).trans hL)).1
  have hq (y) (hy : y ∈ Icc τ z.1) :
      |α U i (event U i z y)| ≤ A := by rwa [bg.own_label i hbelow (sub hy)]
  have he : τ ∈ Icc 0 z.1 := ⟨e.time_pos.le,ht⟩
  have hlabel := (hshort p T U bg hT h₀ _ (bg.event_below i hbelow he) le_rfl i).next
  have eq : q (α U) i (event U i z τ) = (τ,α U i z) :=
    Prod.ext rfl (bg.own_label i hbelow he)
  rw [eq] at hlabel
  have hm := bound i T (b p) U K z n ε τ bg hbelow e.time_pos.le ht hL hn' hε.1 hε.2.le
    (fun y hy => bg.states _ (bg.event_below i hbelow (sub hy)))
    (fun y hy => ((prior y hy).inside i (hq y hy)).raw) hlabel
  exact hm.mono hε.1.le b₄

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.regional_mixed

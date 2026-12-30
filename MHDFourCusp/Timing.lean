import MHDFourCusp.FourSurfaces
import MHDFourCusp.Order
import MHDFourCusp.Rates
import Mathlib.Tactic.FinCases

/-!
# Ordering the four surfaces and identifying the first missing points

The lead in time of family 7 over family 5 is of order 1/ε. It
dominates every fixed displacement in time and every uniform remainder
of order ε. Compare different transverse points throughout.
-/

set_option autoImplicit false
namespace MHDFourCusp.Cauchy
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary Family
open Filter Set
open scoped Topology
noncomputable section

def TorusPeriodic (f : Y 2 → ℝ) : Prop :=
  ∀ j : Fin 2, Function.Periodic f (Pi.single j (2 * Real.pi) : Y 2)

theorem TorusPeriodic.extremal {f : Y 2 → ℝ} (hf : TorusPeriodic f) (hc : Continuous f) :
    ∃ a b : Y 2, ∀ y, f a ≤ f y ∧ f y ≤ f b := by
  let L := 2 * Real.pi
  have hl : 0 < L := mul_pos (by norm_num) Real.pi_pos
  let K := Icc (0 : Y 2) (fun _ => L)
  have hn : K.Nonempty := ⟨0, le_rfl, fun _ => hl.le⟩
  have hk : IsCompact K := isCompact_Icc
  obtain ⟨a,_,ha⟩ := hk.exists_isMinOn hn hc.continuousOn
  obtain ⟨b,_,hb⟩ := hk.exists_isMaxOn hn hc.continuousOn
  refine ⟨a,b,fun y => ?_⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hl (y 0) 0
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hl (y 1) 0
  rw [zero_add] at hn hm
  let z := y - n • (Pi.single (0 : Fin 2) L : Y 2) - m • (Pi.single (1 : Fin 2) L : Y 2)
  have hz : z ∈ K := by
    simp only [zsmul_eq_mul] at hn hm
    constructor <;> intro i <;> fin_cases i <;>
      simp [z,Pi.single_apply] <;> linarith only [hn.1,hn.2,hm.1,hm.2]
  have he : f z = f y := ((hf 1).sub_zsmul_eq m).trans ((hf 0).sub_zsmul_eq n)
  rw [← he]
  exact ⟨ha hz,hb hz⟩

def TimeOrder (T : SurfaceData) : Prop :=
  ∀ i j : Family, i.index < j.index → ∀ y z, T j z < T i y

def OrderedEvents (T X : SurfaceData) : Prop :=
  TimeOrder T ∧ ∀ i j : Family, i.index < j.index → ∀ y z,
    2 * (T i y - T j z) < X j z - X i y

/-- The perturbation may move each time and each position differently
on the two-dimensional torus. No derivatives are needed for this step. -/
theorem robust_order (B : Family → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T X : SurfaceData,
      (∀ i y, |T i y - i.τ/ε| ≤ B i) →
      (∀ i y, |X i y - i.location/ε| ≤ B i) →
      OrderedEvents T X := by
  have small : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j : Family, i.index < j.index →
      ε*(B i+B j) < i.τ-j.τ ∧
      3*(ε*(B i+B j)) < j.location-i.location-2*(i.τ-j.τ) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i.index < j.index
    · have h₁ := (show Continuous (fun ε : ℝ => ε*(B i+B j)) by fun_prop).continuousAt (x := 0)
      have h₂ := (show Continuous (fun ε : ℝ => 3*(ε*(B i+B j))) by fun_prop).continuousAt (x := 0)
      have he := h₁.eventually (gt_mem_nhds
        (show 0*(B i+B j) < i.τ-j.τ by simpa using sub_pos.mpr (τ_anti h)))
      have he' := h₂.eventually (gt_mem_nhds
        (show 3*(0*(B i+B j)) < j.location-i.location-2*(i.τ-j.τ) by
          simpa using sub_pos.mpr (oriented h)))
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,
        he'.filter_mono nhdsWithin_le_nhds] with ε hε hε' _
      exact ⟨hε,hε'⟩
    · exact Eventually.of_forall fun _ hij => (h hij).elim
  filter_upwards [small,self_mem_nhdsWithin] with ε hε he
  change 0 < ε at he
  intro T X ht hx
  constructor
  · intro i j hij y z
    have hd := (lt_div_iff₀ he).mpr (by rw [mul_comm]; exact (hε i j hij).1 :
      (B i+B j)*ε < i.τ-j.τ)
    rw [sub_div] at hd
    linarith only [hd, (abs_le.mp (ht i y)).1,(abs_le.mp (ht j z)).2]
  · intro i j hij y z
    have hd : 3*(B i+B j) < (j.location-i.location-2*(i.τ-j.τ))/ε := by
      apply (lt_div_iff₀ he).mpr
      linarith only [(hε i j hij).2]
    rw [sub_div, sub_div, mul_div_assoc, sub_div] at hd
    linarith only [hd,(abs_le.mp (ht i y)).2,(abs_le.mp (ht j z)).1,
      (abs_le.mp (hx i y)).2,(abs_le.mp (hx j z)).1]

theorem corrected_order (σ ξ : Family → ℝ) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T X : SurfaceData,
      (∀ i y, |T i y - (i.τ/ε + σ i)| ≤ C*ε) →
      (∀ i y, |X i y - (i.c*T i y + ξ i)| ≤ C*ε) →
      OrderedEvents T X := by
  let A := fun i => |C| + |σ i|
  let B := fun i : Family => max (A i) (|C| + |ξ i| + |i.c| * A i)
  filter_upwards [robust_order B,self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε he hs
  change 0 < ε at he
  intro T X ht hx
  have hC : C*ε ≤ |C| := by
    simpa using mul_le_mul (le_abs_self C) hs.2.le he.le (abs_nonneg C)
  have hA (i : Family) (y : Y 2) : |T i y - i.τ/ε| ≤ A i := by
    rw [show T i y - i.τ/ε = (T i y - (i.τ/ε + σ i)) + σ i by ring]
    exact (abs_add_le _ _).trans (add_le_add ((ht i y).trans hC) le_rfl)
  refine hε T X (fun i y => (hA i y).trans (le_max_left _ _)) ?_
  intro i y
  apply le_trans _ (le_max_right _ _)
  rw [show X i y - i.location/ε = (X i y - (i.c*T i y + ξ i) + ξ i) +
    i.c * (T i y - i.τ/ε) by unfold location; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_add_le _ _).trans (add_le_add ((hx i y).trans hC) le_rfl)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hA i y) (abs_nonneg _)

variable {T X : SurfaceData} {t : ℝ}

theorem TimeOrder.earliest (h : TimeOrder T)
    (hp : TorusPeriodic (T rightFast)) (hc : Continuous (T rightFast)) :
    ∃ z, Joined.Minimum T (T rightFast z) := by
  obtain ⟨z,_,hz⟩ := hp.extremal hc
  refine ⟨z,?_,rightFast,z,rfl⟩
  intro i y
  by_cases hi : i = rightFast
  · rw [hi]; exact (hz y).1
  · exact (h i rightFast (by cases i <;> first | decide | contradiction) y z).le

theorem TimeOrder.first_family (h : TimeOrder T) (hm : Joined.Minimum T t)
    {i : Family} {y : Y 2} (he : t = T i y) : i = rightFast := by
  by_contra hi
  have lt := h i rightFast (by cases i <;> first | decide | contradiction) y y
  exact lt.not_le (he.ge.trans (hm.1 rightFast y))

theorem TimeOrder.separate {i j : Family} (h : TimeOrder T) (hij : i.index < j.index)
    (hp : ∀ i, TorusPeriodic (T i)) (hc : ∀ i, Continuous (T i)) :
    ∃ y z, (∀ w, T j w ≤ T j z) ∧ T j z < T i y ∧ (∀ w, T i y ≤ T i w) := by
  obtain ⟨y,_,hy⟩ := (hp i).extremal (hc i)
  obtain ⟨_,z,hz⟩ := (hp j).extremal (hc j)
  exact ⟨y,z,fun w => (hz w).2,h i j hij y z, fun w => (hy w).1⟩

theorem Joined.first_fast {P : FullBoundary.Problem 2 MHD.State} {R : Height}
    (J : Joined P R T X) (d : Development P) (hd : Greatest d)
    (ord : TimeOrder T) (hm : Joined.Minimum T t) (extra : Joined.Extra P R t)
    (x : ℝ) (y : Y 2) :
    event t x y ∉ d.dom ↔ t = T rightFast y ∧ x = X rightFast y := by
  rw [J.first_slice d hd hm extra]
  constructor
  · rintro ⟨i,hi,hx⟩
    rw [← ord.first_family hm hi]
    exact ⟨hi,hx⟩
  · exact fun h => ⟨_,h⟩

end
end MHDFourCusp.Cauchy

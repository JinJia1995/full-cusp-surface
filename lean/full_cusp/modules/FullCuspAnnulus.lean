import FullCuspAtlas

/-!
# A physical gradient estimate at one label

The outer part of a native chart can lie beyond the interval on which
the spacing is convex. A positive lower bound on the spacing suffices
there. The graph identities are needed only as germs at the label in
question.
-/
namespace Cusp.FullAtlas
open Set Filter Cartesian Chain
open scoped Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gradient_at_label {U : Space n → E} {P : Y n → ℝ → ℝ} {Q : Y n → ℝ → E}
    {t a J c C : ℝ} {y : Y n} {v : E}
    (hc : 0 < c) (hC : 0 < C) (low : c ≤ J)
    (regular : DifferentiableAt ℝ U (event t (P y a) y))
    (actual : ∀ᶠ z in 𝓝 y, ∀ᶠ b in 𝓝 a, U (event t (P z b) z) = Q z b)
    (hp : HasDerivAt (P y) J a) (hq : HasDerivAt (Q y) v a)
    (first : J ≤ C ∧ ‖v‖ ≤ C ∧
      ∀ i : Fin n, ∃ (K : ℝ) (W : E), |K| ≤ C ∧ ‖W‖ ≤ C ∧
        HasDerivAt (fun h : ℝ => P (y + h • (Pi.single i 1 : Y n)) a) K 0 ∧
        HasDerivAt (fun h : ℝ => Q (y + h • (Pi.single i 1 : Y n)) a) W 0) :
    spatialGradSize U (event t (P y a) y) ≤ (n+1 : ℕ) * (C + 2*C*C) / c := by
  let p := event t (P y a) y
  let dx := directional e (some 0) U p
  have pos := hc.trans_le low
  have axial : J • dx = v := by
    have hh : HasDerivAt (fun b => event t (P y b) y) (J • e (some 0)) a :=
      ((hp.smul_const (e (n := n) (some 0))).const_add (t • e none)).add_const (liftY y)
    have hu := regular.hasFDerivAt.comp_hasDerivAt a hh
    rw [map_smul] at hu
    exact hu.unique (hq.congr_of_eventuallyEq actual.self_of_nhds)
  have hd : J * ‖dx‖ ≤ C := by
    have tmp := first.2.1
    rwa [← axial,norm_smul,Real.norm_eq_abs,abs_of_pos pos] at tmp
  have lateral (i : Fin n) :
      ∃ (K : ℝ) (W : E), |K| ≤ C ∧ ‖W‖ ≤ C ∧
        directional e (some i.succ) U p + K • dx = W := by
    obtain ⟨K,W,hK,hW,dP,dQ⟩ := first.2.2 i
    refine ⟨K,W,hK,hW,?_⟩
    let w := fun h : ℝ => y + h • (Pi.single i 1 : Y n)
    have w0 : w 0 = y := by simp [w]
    have cw : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
    have hL : HasDerivAt (fun h => liftY (w h)) (e (some i.succ)) 0 := by
      simp only [w,liftY_step]
      simpa only [one_smul] using
        ((hasDerivAt_id' (0:ℝ)).smul_const (e (some i.succ))).const_add (liftY y)
    have hg : HasDerivAt (fun h => event t (P (w h) a) (w h))
        (K • e (some 0) + e (some i.succ)) 0 :=
      ((dP.smul_const (e (n := n) (some 0))).const_add (t • e none)).add hL
    have hu := regular.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by rw [w0])
    rw [map_add,map_smul,add_comm] at hu
    have lim : Tendsto w (𝓝 0) (𝓝 y) := w0 ▸ cw.tendsto 0
    exact hu.unique (dQ.congr_of_eventuallyEq
      ((lim.eventually actual).mono fun _ h => h.self_of_nhds))
  have each (j : Fin (n+1)) : J * ‖directional e (some j) U p‖ ≤ C + 2*C*C := by
    cases j using Fin.cases with
    | zero => exact hd.trans (le_add_of_nonneg_right (by positivity))
    | succ i =>
      obtain ⟨K,W,hK,hW,he⟩ := lateral i
      rw [eq_sub_of_add_eq he]
      apply (mul_le_mul_of_nonneg_left (norm_sub_le W (K • dx)) pos.le).trans
      rw [norm_smul,Real.norm_eq_abs,mul_add,mul_left_comm J |K|]
      have hl := mul_le_mul first.1 hW (norm_nonneg _) hC.le
      have hr := mul_le_mul hK hd (mul_nonneg pos.le (norm_nonneg _)) hC.le
      linarith only [hl,hr,hC]
  rw [le_div_iff₀ hc, mul_comm]
  have nn : 0 ≤ spatialGradSize U p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  apply (mul_le_mul_of_nonneg_right low nn).trans
  rw [spatialGradSize,Finset.mul_sum]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)).trans_eq (by
    simp [mul_add])

end Cusp.FullAtlas

#print axioms Cusp.FullAtlas.gradient_at_label

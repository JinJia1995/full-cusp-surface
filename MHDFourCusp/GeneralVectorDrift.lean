import MHDFourCusp.GeneralVectorMixed
import MHDFourCusp.TiltedNativePhysicalFirst

/-!
# Uniform physical drift on the three-dimensional graph
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.Centered
open Cusp FullShear Set Filter
open Divergence (Point dt dx)
open PressureWord (Index Word jet step jet_cons)
open scoped ContDiff Topology

theorem uniform_decoded_first_drift {u₀ : State} {I : Type} {K : Set Aux}
    (hK : IsCompact K) (hsub : K ⊆ domain) (r E : ℝ) (hE : 0 ≤ E)
    (R : I → Space → ℝ) (g : I → Datum) (F : I → Extended)
    (hStep : ∀ i, Step u₀ K r E (R i) (g i) (F i))
    (hR : ∀ i, ContDiff ℝ ∞ (R i))
    (hSlope : ∀ i x, slopeSize (grad (R i) x) ≤ 9/16) :
    ∃ C ≥ (0:ℝ), ∀ i x (s : ℝ), 0 ≤ s → s < r →
      let p₀ := event (R i x) x
      let p := event (s+R i x) x
      ‖decode (R i) (F i) p-decode (R i) (F i) p₀‖ ≤ C*s ∧
        ∀ j : Index,
          ‖step j (decode (R i) (F i)) p-step j (decode (R i) (F i)) p₀‖ ≤ C*s := by
  let S := {z : I × Point // |clock z.2| < r}
  obtain ⟨A,hA,hB⟩ := uniform_native_low_mixed (I := S) hK hsub E r hE
    (fun z => R z.val.1) (fun z => g z.val.1) (fun z => F z.val.1) (fun z => z.val.2)
    (fun z => hStep z.val.1) (fun z => z.property)
  let L := (Aug.physical (E := State) (W := SlopeState))
  refine ⟨‖L‖*(2*A),by positivity,?_⟩
  intro i x s hs hr
  let f := F i
  have hFs := (hStep i).smooth
  have ht (t : ℝ) : HasDerivAt (fun t => event t x) dt t := by
    simpa only [one_smul] using
      ((hasDerivAt_id' t).smul_const dt).add_const (Cartesian.spatial 2 x)
  have hBounds (β : Word) (hβ : β.length ≤ 1) :
      ‖jet β f (event s x)-jet β f (event 0 x)‖ ≤ A*s := by
    have hder (t : ℝ) : HasDerivAt (fun t => jet β f (event t x))
        (step none (jet β f) (event t x)) t :=
      ((PressureWord.jet_smooth hFs.contDiffAt β).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (ht t)
    have hb (t : ℝ) (ht' : t ∈ Icc 0 s) : ‖deriv (fun t => jet β f (event t x)) t‖ ≤ A := by
      rw [(hder t).deriv]
      have hz : |clock (event t x)| < r := by
        rw [clock_event,abs_of_nonneg ht'.1]
        exact ht'.2.trans_lt hr
      have eqAll (w : Word) (G : Point → Aux) :
          step none (jet w G) = jet (w++[none]) G := by
        induction w generalizing G with
        | nil => rfl
        | cons j w ih =>
          simp only [List.cons_append,jet_cons]
          exact ih (step j G)
      have eq := eqAll β f
      rw [eq]
      exact hB ⟨(i,event t x),hz⟩ (β++[none]) (by simp only [List.length_append, List.length_singleton]; omega)
    simpa only [sub_zero,Real.norm_eq_abs,abs_of_nonneg hs] using
      (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (hder t).differentiableAt) hb
        (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  have hbase : ‖f (event s x)-f (event 0 x)‖ ≤ A*s := hBounds [] (by simp)
  have hi (j : Index) : ‖step j f (event s x)-step j f (event 0 x)‖ ≤ A*s :=
    hBounds [j] (by simp)
  have hslope (j : Index) : |j.elim 0 (grad (R i) x)| ≤ 1 := by
    cases j with
    | none => change |(0:ℝ)| ≤ 1; norm_num
    | some j =>
      change |grad (R i) x j| ≤ 1
      exact ((Finset.single_le_sum (fun j _ => abs_nonneg (grad (R i) x j))
        (Finset.mem_univ j)).trans (hSlope i x)).trans (by norm_num)
  dsimp only
  constructor
  · have h0 : shift (R i) (event 0 x) = event (R i x) x := by rw [shift_event,zero_add]
    rw [← shift_event (R i) s x,← h0,decode_shift,decode_shift]
    change ‖L (f (event s x))-L (f (event 0 x))‖ ≤ _
    rw [← map_sub,mul_assoc]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hbase.trans
        (mul_le_mul_of_nonneg_right (by linarith only [hA]) hs)) (norm_nonneg L))
  · intro j
    have h0 := decoded_first_at_shift (R i) (F i) (hR i) hFs 0 x j
    rw [zero_add] at h0
    rw [decoded_first_at_shift _ _ (hR i) hFs s, h0]
    let a := j.elim 0 (grad (R i) x)
    rw [← map_sub,mul_assoc]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    have hlin : step j f (event s x)-a • step none f (event s x) -
        (step j f (event 0 x)-a • step none f (event 0 x)) =
      (step j f (event s x)-step j f (event 0 x)) -
        a • (step none f (event s x)-step none f (event 0 x)) := by
      rw [smul_sub]
      abel
    rw [hlin]
    have hsmall : ‖a • (step none f (event s x)-step none f (event 0 x))‖ ≤ A*s := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hi none) (abs_nonneg a)).trans
        (mul_le_of_le_one_left (mul_nonneg hA hs) (hslope j))
    exact ((norm_sub_le _ _).trans (add_le_add (hi j) hsmall)).trans_eq (by ring)

end MHDFourCusp.MHD.GraphVector.Centered
end
#print axioms MHDFourCusp.MHD.GraphVector.Centered.uniform_decoded_first_drift

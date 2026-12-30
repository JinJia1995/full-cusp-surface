import MHDFourCusp.TiltedNativeMixedJets
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The full Cartesian first jet stays close during the finite-energy
restart. The graph gradient is fixed along each physical vertical
line, so converting both endpoint jets costs the slope but no
derivative of the slope. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullShear Set Filter
open Divergence (Point dt dx)
open PressureWord (Index Word jet step jet_cons)
open scoped ContDiff Topology

theorem decoded_first_at_shift (R : Space → ℝ) (F : Extended)
    (hR : ContDiff ℝ ∞ R) (hF : ContDiff ℝ ∞ F) (s : ℝ) (x : Space) (j : Index) :
    step j (decode R F) (event (s+R x) x) =
      Aug.physical (step j F (event s x) -
        (j.elim 0 (grad R x)) • step none F (event s x)) := by
  let p := event (s+R x) x
  let L := Cartesian.spaceProj 2
  have hL : L p = x := by
    have hzero : L dt = 0 := by
      funext j
      simp [L,Cartesian.spaceProj,dt,Cartesian.e]
    simp [L,p,event,hzero]
  have hs : shift (-R) p = event s x := by
    dsimp [p]
    rw [shift_event]
    simp
  have hg (j : Index) : fderiv ℝ R x (L (Cartesian.e j)) = j.elim 0 (grad R x) := by
    cases j with
    | none =>
      have h0 : L (Cartesian.e (none : Index)) = 0 := by
        funext j
        simp [L,Cartesian.spaceProj,Cartesian.e]
      simp [h0]
    | some j =>
      rw [← Cartesian.spatial_single,show L (Cartesian.spatial 2 (Pi.single j 1)) =
        (Pi.single j 1 : Space) from Cartesian.spaceProj_spatial _]
      rfl
  let T := ((fderiv ℝ R x).comp L).smulRight dt
  have hShift : HasFDerivAt (shift (-R)) (ContinuousLinearMap.id ℝ Point - T) p := by
    have h₀ : HasFDerivAt R (fderiv ℝ R x) (L p) := by
      rw [hL]
      exact (hR.differentiable (by simp) x).hasFDerivAt
    have h := (h₀.comp p L.hasFDerivAt).smul_const dt
    change HasFDerivAt (fun z => R (L z) • dt) T p at h
    have he := (hasFDerivAt_id (𝕜 := ℝ) (x := p)).sub h
    convert he using 1
    funext z
    simp [shift,L,sub_eq_add_neg,neg_smul]
  have he := (Aug.physical (E := State) (W := SlopeState)).hasFDerivAt.comp p
    (((hF.differentiable (by simp) (shift (-R) p)).hasFDerivAt).comp p hShift)
  change fderiv ℝ ((Aug.physical (E := State) (W := SlopeState)) ∘ F ∘ shift (-R))
    p (Cartesian.e j) = _
  rw [he.fderiv]
  change Aug.physical (fderiv ℝ F (shift (-R) p)
    (Cartesian.e j - (fderiv ℝ R x (L (Cartesian.e j))) • dt)) = _
  rw [hs,hg,map_sub,map_smul]
  rfl

theorem uniform_decoded_first_drift {I : Type} {K : Set Aux}
    (hK : IsCompact K) (hsub : K ⊆ domain) (r E : ℝ) (hE : 0 ≤ E)
    (R : I → Space → ℝ) (g : I → Datum) (F : I → Extended)
    (hStep : ∀ i, Step K r E (R i) (g i) (F i))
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

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_decoded_first_drift

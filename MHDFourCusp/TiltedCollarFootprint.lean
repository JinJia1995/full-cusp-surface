import MHDFourCusp.TiltedCollarRescale
import BranchInverse

/-!
# The whole Cartesian microball lies in the physical entrance

Use the entrance graph on its periodic lift.  Transverse translations
are thus unrestricted; all width conditions concern the pressure label.
On a segment of radius `r` around a centre with `|b| ≥ 2*r`, the
quadratic lower bound for the spacing gives a physical margin `c*r^3`.
This pays both the transverse displacement and the longitudinal one.
The inverse is produced separately as a smooth germ at each sample.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse
open Cusp Set Filter Topology
open scoped ContDiff
local notation "S" => Strip.Point 2
local notation "e₀" => (Pi.single 0 1 : Strip.Point 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
  {x y z p : S} {Φ : S → ℝ} {f u : S → E} {base : E}
  {A B c r R σ Δ b₁ ε : ℝ}

def imagePoint (Φ : S → ℝ) (y : S) : S := y + (Φ y - y 0) • e₀

@[simp] theorem imagePoint_zero (Φ : S → ℝ) (y : S) : imagePoint Φ y 0 = Φ y := by
  simp [imagePoint]

@[simp] theorem imagePoint_succ (Φ : S → ℝ) (y : S) (j : Fin 2) :
    imagePoint Φ y j.succ = y j.succ := by simp [imagePoint]

private theorem slab_convex (R : ℝ) : Convex ℝ {w : S | |w 0| < R} := by
  simpa only [preimage,mem_Ioo,abs_lt] using
    (convex_Ioo (𝕜 := ℝ) (-R) R).linear_preimage axis.toLinearMap

private theorem vertical_root {a : ℝ} (hr : 0 < r) (hc : 0 < c)
    (buffer : |a-Φ x| < c*r^3) (away : 2*r ≤ |x 0|) (width : |x 0|+r < R)
    (smooth : ∀ w : S, |w 0| < R → ContDiffAt ℝ ∞ Φ w)
    (floor : ∀ w : S, |w 0| < R → c*(w 0)^2 ≤ fderiv ℝ Φ w e₀) :
    ∃ t : ℝ, |t| < r ∧ Φ (x+t • e₀) = a ∧
      r ≤ |(x+t • e₀) 0| ∧ |(x+t • e₀) 0| < R := by
  let L := fun t : ℝ => x + t • e₀
  let D := fun t => fderiv ℝ Φ (L t) e₀
  have mem (t : ℝ) (ht : t ∈ Icc (-r) r) : r ≤ |L t 0| ∧ |L t 0| < R := by
    have h := abs_le.mpr ht
    have prev := abs_sub (x 0+t) t
    rw [add_sub_cancel_right] at prev
    rw [show L t 0 = x 0+t by simp [L]]
    exact ⟨by linarith only [h,away,prev],
      (abs_add_le _ _).trans_lt (by linarith only [h,width])⟩
  have deriv (t : ℝ) (ht : t ∈ Icc (-r) r) : HasDerivAt (Φ ∘ L) (D t) t := by
    have line : HasDerivAt L e₀ t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e₀).const_add x
    exact ((smooth _ (mem t ht).2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t line
  have lower (t : ℝ) (ht : t ∈ Icc (-r) r) : c*r^2 ≤ D t := by
    have hi := pow_le_pow_left₀ hr.le (mem t ht).1 2
    rw [sq_abs] at hi
    exact (mul_le_mul_of_nonneg_left hi hc.le).trans (floor _ (mem t ht).2)
  have order := neg_lt_self hr
  have mid : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  obtain ⟨s,hs,ls⟩ := FromGraph.branch_secant deriv (left_mem_Icc.mpr order.le) mid
    (neg_lt_zero.mpr hr)
  obtain ⟨t,ht,rt⟩ := FromGraph.branch_secant deriv mid (right_mem_Icc.mpr order.le) hr
  have middle : (Φ ∘ L) 0 = Φ x := by simp [L]
  rw [zero_sub,neg_neg,middle] at ls
  rw [sub_zero,middle] at rt
  have left : (Φ ∘ L) (-r) < a := by
    linarith only [ls,(abs_lt.mp buffer).1,mul_le_mul_of_nonneg_right (lower s hs) hr.le]
  have right : a < (Φ ∘ L) r := by
    linarith only [rt,(abs_lt.mp buffer).2,mul_le_mul_of_nonneg_right (lower t ht) hr.le]
  obtain ⟨b,hb,hit,_⟩ := FromGraph.branch_root order.le deriv
    (fun j hj => (mul_pos hc (pow_pos hr 2)).trans_le (lower j hj)) left right
  exact ⟨b,abs_lt.mpr hb,hit,mem b (Ioo_subset_Icc_self hb)⟩

/-- All samples, including the faces of the closed microball, have an
interior preimage separated from the central label. No inverse is input. -/
theorem footprint (hr : 0 < r) (hc : 0 < c) (hA : 0 ≤ A) (hs : 0 < σ)
    (buffer : 2*(A+1)*σ < c*r^3) (away : 2*r ≤ |y 0|) (width : |y 0|+r < R)
    (smooth : ∀ w : S, |w 0| < R → ContDiffAt ℝ ∞ Φ w)
    (first : ∀ w : S, |w 0| < R → ‖fderiv ℝ Φ w‖ ≤ A)
    (floor : ∀ w : S, |w 0| < R → c*(w 0)^2 ≤ fderiv ℝ Φ w e₀)
    (hz : ‖z‖ ≤ 2) :
    ∃ q : S, imagePoint Φ q = imagePoint Φ y + σ • z ∧
      r ≤ |q 0| ∧ |q 0| < R ∧ |q 0-y 0| < r := by
  let v : S := Fin.cases 0 (fun j => z j.succ)
  have hv : ‖v‖ ≤ 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr ?_
    intro i
    cases i using Fin.cases with
    | zero => simp [v]
    | succ j => exact (norm_le_pi_norm z j.succ).trans hz
  let x := y + σ • v
  have eq : x 0 = y 0 := by simp [x,v]
  have hy : |y 0| < R := by linarith only [hr,width]
  have hx : |x 0| < R := eq.symm ▸ hy
  have move := (slab_convex R).norm_image_sub_le_of_norm_fderiv_le
    (fun a ha => (smooth a ha).differentiableAt (by simp)) first
    (show y ∈ {w : S | |w 0| < R} from hy) (show x ∈ {w : S | |w 0| < R} from hx)
  have dist : ‖x-y‖ ≤ σ*2 := by
    rw [show x-y = σ • v by exact add_sub_cancel_left _ _,norm_smul,
      Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left hv hs.le
  rw [Real.norm_eq_abs] at move
  have hZ : |z 0| ≤ 2 := (norm_le_pi_norm z 0).trans hz
  have err : |(imagePoint Φ y + σ • z) 0 - Φ x| < c*r^3 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,imagePoint_zero]
    rw [show Φ y + σ*z 0 - Φ x = σ*z 0 - (Φ x-Φ y) by ring]
    apply (abs_sub _ _).trans_lt
    rw [abs_mul,abs_of_pos hs]
    linarith only [buffer,move,mul_le_mul_of_nonneg_left dist hA,
      mul_le_mul_of_nonneg_left hZ hs.le]
  obtain ⟨t,ht,hit,low,high⟩ := vertical_root hr hc err (by rwa [eq]) (by rwa [eq]) smooth floor
  refine ⟨x+t • e₀,?_,low,high,?_⟩
  · funext i
    cases i using Fin.cases with
    | zero => rw [imagePoint_zero,hit]
    | succ j => simp [x,v]
  · simpa [eq] using (show |t| < r from ht)

private theorem image_injective (h : ContDiffAt ℝ ∞ Φ x) (hn : 0 < fderiv ℝ Φ x e₀) :
    Function.Injective (fderiv ℝ (imagePoint Φ) x) := by
  have d := (hasFDerivAt_id x).add
    (((h.differentiableAt (by simp)).hasFDerivAt.sub axis.hasFDerivAt).smul_const e₀)
  have eq (v : S) :
      fderiv ℝ (imagePoint Φ) x v = v + (fderiv ℝ Φ x v - v 0) • e₀ :=
    DFunLike.congr_fun d.fderiv v
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [eq] at hv
  obtain ⟨a,rfl⟩ : ∃ a : ℝ, v = a • e₀ :=
    ⟨-(fderiv ℝ Φ x v - v 0),by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv⟩
  have coord := congrFun hv 0
  have hmul : a*fderiv ℝ Φ x e₀ = 0 := by simpa [map_smul] using coord
  rw [(mul_eq_zero.mp hmul).resolve_right hn.ne',zero_smul]

/-- A local smooth inverse in the full three-dimensional sample space,
not just a scalar inverse separately on each transverse line. -/
theorem inverse_germ (hx : |x 0| < R) (hit : imagePoint Φ x = p)
    (smooth : ∀ w : S, |w 0| < R → ContDiffAt ℝ ∞ Φ w)
    (pos : 0 < fderiv ℝ Φ x e₀) :
    ∃ G : S → S, G p = x ∧ ContDiffAt ℝ ∞ G p ∧
      (∀ᶠ w in 𝓝 p, imagePoint Φ (G w) = w) ∧
      (∀ᶠ w in 𝓝 p, ∀ j : Fin 2, G w j.succ = w j.succ) ∧
      (∀ᶠ w in 𝓝 p, Φ (G w) = w 0) ∧ ∀ᶠ q in 𝓝 x, G (imagePoint Φ q) = q := by
  subst p
  have near : ∀ᶠ w in 𝓝 x, |w 0| < R :=
    (continuousAt_apply (0 : Fin 3) x).abs.eventually (gt_mem_nhds hx)
  have reg : ∀ᶠ w in 𝓝 x, ContDiffAt ℝ ∞ (imagePoint Φ) w := by
    filter_upwards [near] with w hw
    exact contDiffAt_id.add (((smooth w hw).sub axis.contDiff.contDiffAt).smul contDiffAt_const)
  obtain ⟨G,center,right,left⟩ := Branch.smooth_local_inverse (imagePoint Φ) x reg
    (image_injective (smooth _ hx) pos)
  have inv := right.mono fun _ h => h.2.1
  refine ⟨G,center,right.self_of_nhds.1,inv,?_,?_,left⟩
  · filter_upwards [inv] with w hw
    intro j
    exact (imagePoint_succ Φ (G w) j).symm.trans (congrFun hw j.succ)
  · filter_upwards [inv] with w hw
    exact (imagePoint_zero Φ (G w)).symm.trans (congrFun hw 0)

/-- Only the entrance on the lifted strip is tested.  In particular no
regularity of the physical field away from its parametrized values is
needed. The control of transverse derivatives follows from `position`. -/
structure FootData (Φ : S → ℝ) (f u : S → E) (base : E)
    (R c A B ε : ℝ) (N : ℕ) : Prop where
  smooth : ∀ q : S, |q 0| < R → ContDiffAt ℝ ∞ Φ q
  floor : ∀ q : S, |q 0| < R → c*(q 0)^2 ≤ fderiv ℝ Φ q e₀
  position : ∀ q : S, |q 0| < R → ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j Φ q‖ ≤ A
  regular : ∀ q : S, |q 0| < R → ContDiffAt ℝ ∞ f q
  value : ∀ q : S, |q 0| < R → ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j f q‖ ≤ A
  close : ∀ q : S, |q 0| < R → ‖f q - base‖ ≤ B*ε
  physical : ∀ q : S, |q 0| < R → f q = u (imagePoint Φ q)

/-- The aperture and the margin hold uniformly in the centre and in
the scale, in particular for reciprocal integer scales at most ε⁸. -/
theorem footprint_margin (hΔ : 0 < Δ) (hc : 0 < c) (hR : b₁ < R) (A : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, b₁ + Δ*ε^2/8 < R ∧ 2*(A+1)*ε^8 < c*(Δ*ε^2/8)^3 := by
  have width : ∀ᶠ e : ℝ in 𝓝 0, b₁ + Δ*e^2/8 < R :=
    (show ContinuousAt (fun e : ℝ => b₁ + Δ*e^2/8) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hR)
  have gap : ∀ᶠ e : ℝ in 𝓝 0, 2*(A+1)*e^2 < c*(Δ/8)^3 :=
    (show ContinuousAt (fun e : ℝ => 2*(A+1)*e^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using (show 0 < c*(Δ/8)^3 by positivity))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds width,
    eventually_nhdsWithin_of_eventually_nhds gap,self_mem_nhdsWithin] with e hw hg he
  have hp : 0 < e := he
  refine ⟨hw,?_⟩
  linarith only [mul_lt_mul_of_pos_right hg (pow_pos hp 6)]

def footPrice (A c Δ : ℝ) (N : ℕ) :=
  fieldPrice A (price A (1+(c*(Δ/8)^2)⁻¹*(A+‖axis‖+1)) N) N

theorem footPrice_nonneg (hA : 0 ≤ A) (c Δ : ℝ) (N : ℕ) : 0 ≤ footPrice A c Δ N :=
  fieldPrice_nonneg hA (zero_le_one.trans ((le_max_left _ _).trans (price_lower _ _ _))) N

/-- Pointwise input for the physical microball.  The spacing at the
preimage is at least `c*(Δ/8)^2 * ε^4`, not a fixed positive constant. -/
theorem FootData.sample (data : FootData Φ f u base R c A B ε N)
    (hN : 1 ≤ N) (hΔ : 0 < Δ) (hc : 0 < c) (hA : 0 ≤ A)
    (he : 0 < ε) (hu : ε ≤ 1) (hs : 0 < σ) (hσ : σ ≤ ε^8)
    (buffer : 2*(A+1)*ε^8 < c*(Δ*ε^2/8)^3)
    (away : Δ*ε^2/4 ≤ |y 0|) (width : |y 0|+Δ*ε^2/8 < R) (hz : ‖z‖ ≤ 2) :
    let p := imagePoint Φ y + σ • z
    ContDiffAt ℝ ∞ u p ∧ ‖u p - base‖ ≤ B*ε ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N → ‖iteratedFDeriv ℝ n u p‖ ≤ footPrice A c Δ N/ε^(8*n-4) := by
  let p := imagePoint Φ y + σ • z
  have first (q : S) (hq : |q 0| < R) : ‖fderiv ℝ Φ q‖ ≤ A := by
    have h := data.position q hq 1 le_rfl hN
    rwa [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero] at h
  have rpos : 0 < Δ*ε^2/8 := by positivity
  obtain ⟨q,hit,lo,hi,_⟩ := footprint rpos hc hA hs
    ((mul_le_mul_of_nonneg_left hσ (by positivity)).trans_lt buffer)
    (by linarith only [away] : 2*(Δ*ε^2/8) ≤ |y 0|) width data.smooth first data.floor hz
  have rate : c*(Δ/8)^2*ε^4 ≤ fderiv ℝ Φ q e₀ := by
    have gap := pow_le_pow_left₀ rpos.le lo 2
    rw [sq_abs] at gap
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left gap hc.le).trans (data.floor q hi))
    exact le_of_eq (by ring)
  have hC : 0 < c*(Δ/8)^2 := by positivity
  obtain ⟨G,center,sm,back,fixed,level,_⟩ := inverse_germ hi hit data.smooth
    ((mul_pos hC (pow_pos he 4)).trans_le rate)
  have high : |G p 0| < R := by rw [show G p = q from center]; exact hi
  have live : ∀ᶠ w in 𝓝 p, |G w 0| < R :=
    ((continuousAt_apply (0 : Fin 3) (G p)).comp sm.continuousAt).abs.eventually
      (gt_mem_nhds high)
  have field : u =ᶠ[𝓝 p] f ∘ G := by
    filter_upwards [live,back] with w hw h
    rw [Function.comp_apply,data.physical _ hw,h]
  have lower : c*(Δ/8)^2*ε^4 ≤ fderiv ℝ Φ (G p) e₀ := by
    rw [show G p = q from center]
    exact rate
  have bound := entrance_field he hu hC hA (data.smooth _ high) sm (data.regular _ high)
    field lower fixed level (data.position _ high) (data.value _ high)
  have atCenter : u p = f (G p) := field.eq_of_nhds
  exact ⟨bound.1,atCenter.symm ▸ data.close _ high,bound.2⟩

/-- The constants and the amplitude threshold precede the physical
datum, its centre, the choice of periodic lift, and the dilation. -/
theorem normalized_footprint (base : E) (hN : 1 ≤ N) (hΔ : 0 < Δ) (hc : 0 < c)
    (hA : 0 ≤ A) (B : ℝ) (hR : b₁ < R) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {Φ : S → ℝ} {f u : S → E} {y : S} {σ : ℝ},
      FootData Φ f u base R c A B ε N → 0 < σ → σ ≤ ε^8 →
      Δ*ε^2/4 ≤ |y 0| → |y 0| ≤ b₁ →
      ∀ z : S, ‖z‖ ≤ 2 →
        let g := normalized ε σ (imagePoint Φ y) base u
        ContDiffAt ℝ ∞ g z ∧
          ∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n g z‖ ≤ max B (footPrice A c Δ N) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,footprint_margin hΔ hc hR A] with ε he fee
  intro Φ f u y σ data hs hσ away outer
  exact normalized_ball he.1 he.2.le hs hσ (footPrice_nonneg hA c Δ N)
    (fun _ hz => data.sample hN hΔ hc hA he.1 he.2.le hs hσ fee.2 away
      ((add_le_add outer le_rfl).trans_lt fee.1) hz)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.footprint
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.inverse_germ
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.normalized_footprint

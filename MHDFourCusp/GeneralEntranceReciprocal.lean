import MHDFourCusp.GeneralEntranceNonlinear

/-!
# Linear loss in the order for the reciprocal spacing
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff


variable {S : Type} {p : S → Point} {N : ℕ} {r : S → ℝ} {f : S → Point → ℝ}

theorem power_step {g : Point → ℝ} {x : Point} (h : DifferentiableAt ℝ g x)
    (hx : 0 < g x) (r : ℝ) (a : ℕ) (i : Index) :
    step i (fun y => r * (g y)⁻¹ ^ (a+1)) x =
      (-(↑(a+1) : ℝ)) * (r * (g x)⁻¹ ^ (a+2)) * step i g x := by
  have eq := ((((hasDerivAt_inv hx.ne').pow (a+1)).comp_hasFDerivAt x h.hasFDerivAt).const_mul r)
  refine (DFunLike.congr_fun eq.fderiv (Cartesian.e i)).trans ?_
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,Nat.add_sub_cancel,← inv_pow,
    pow_add,Function.comp_apply]
  change _ = _ * fderiv ℝ g x (Cartesian.e i)
  ring

/-- Every additional derivative of the reciprocal costs at most
one further power of the reciprocal of the lower bound. -/
theorem inverse_jet (h : SmoothJetBound p N f) (hx : ∀ s, 0 < f s (p s))
    (hr : ∀ s, r s ∈ Ioc (0:ℝ) 1) (base : Bound (fun s => r s * (f s (p s))⁻¹)) (a : ℕ) :
    SmoothJetBound p N (fun s y => r s^(N+(a+1)) * (f s y)⁻¹ ^ (a+1)) := by
  induction N generalizing a with
  | zero =>
    refine ⟨fun s => contDiffAt_const.mul (((h.1 s).inv (hx s).ne').pow _),?_⟩
    intro α ha
    have : α = [] := List.length_eq_zero_iff.mp (by omega)
    subst α
    obtain ⟨C,hC,hb⟩ := base
    refine ⟨C^(a+1),by positivity,fun s => ?_⟩
    change ‖r s ^ (0+(a+1)) * (f s (p s))⁻¹ ^ (a+1)‖ ≤ _
    rw [zero_add,← mul_pow,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb s) _
  | succ j ih =>
    have small : SmoothJetBound p j (fun s _ => r s) :=
      constant (B := 1) (fun s => by rw [Real.norm_eq_abs,abs_of_pos (hr s).1]; exact (hr s).2)
    have lo := small.smul (ih h.reduce a)
    refine unsplit (fun s => contDiffAt_const.mul
      (((h.1 s).inv (hx s).ne').pow _)) ((lo.2 [] (Nat.zero_le _)).congr ?_) ?_
    · intro s
      change r s * (r s^(j+(a+1))*_) = r s^(j+1+(a+1)) * _
      rw [← mul_assoc,← pow_succ',show j+(a+1)+1 = j+1+(a+1) by omega]
    intro i
    apply (((SmoothJetBound.const (-(↑(a+1) : ℝ))).smul
      (ih h.reduce (a+1))).smul (h.diff i)).germ
    intro s
    filter_upwards [Sample.diff_near (h.1 s),
      (h.1 s).continuousAt.eventually (lt_mem_nhds (hx s))] with y hy pos
    rw [power_step hy pos,show j+1+(a+1) = j+(a+1+1) by omega]
    rfl

theorem inverse_weighted (h : SmoothJetBound p N f) (hx : ∀ s, 0 < f s (p s))
    (hr : ∀ s, r s ∈ Ioc (0:ℝ) 1) (base : Bound (fun s => r s * (f s (p s))⁻¹)) :
    SmoothJetBound p N (fun s y => r s^(N+1) * (f s y)⁻¹) := by
  simpa only [zero_add,pow_one] using inverse_jet h hx hr base 0

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.power_step
#print axioms MHDFourCusp.MHD.General.Entry.inverse_jet
#print axioms MHDFourCusp.MHD.General.Entry.inverse_weighted

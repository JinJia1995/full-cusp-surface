import MHDFourCusp.GeneralPhysicalProfileLimit

/-!
# Recovering the cusp coefficients from physical pressure
-/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open FullAtlas (event)
open PressureRows (Eigen Args db)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (past since angle_in)
open PressureWord.Top.Joint.Fiber.Wave.Signed (derivative amplitude physicalColumn numerator covector residue)
open CartesianEnergy.FiniteLimit
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {i : Family} {n : ℕ} {b : PencilBounds} {c : IncomingBounds} {e : Eigen}
    {C : Set (PencilBounds × IncomingBounds)} {A B β ε t₀ : ℝ} {T Y L : Angles → ℝ}
    {Φ : X → ℝ} {F : X → PressureWord.Q} {G : X → X →L[ℝ] PressureWord.Q} {z : Angles}

/-- At a contact, d = -J_t, B = J_aa / 6 and R = q_a. The pressure entries of
the trace coefficient and of the derivative residue determine B and d. -/
def ContactLaw (v : Development (Cauchy.problem S g)) (i : Family) (e : Eigen)
    (A β ε t₀ : ℝ) (T Y : Angles → ℝ) (z : Angles) (xc : ℝ → ℝ)
    (x : Args) (R : State) (d B : ℝ) : Prop :=
  let θ := gauge i β
  let H := (B^((1:ℝ)/3))⁻¹ • R
  let P := residue e θ x (angularGradient T z)
  TraceEstimate v A ε t₀ (T z) (Y z) z B x.1 R ∧
  GradientEstimate v i A β ε t₀ (T z) (Y z) z xc ∧
  SharpTrace (physicalTrace v (T z) z) (Y z) H ∧
  BranchPole e θ v i ε T Y z xc x R d ∧
  e.Regular x ∧ R = ε • e.vector x ∧ R = amplitude ε θ x • physicalColumn e θ x ∧
  H p ≠ 0 ∧ B = (ε*θ / H p)^3 ∧
  P db p ≠ 0 ∧ P db p = ε*θ/d ∧
  (∀ h, P h = covector e x h • P db) ∧
  Set.range P = Set.range (fun r : ℝ => r • physicalColumn e θ x) ∧
  Tendsto (fun t => (T z-t) * fderiv ℝ v.sol (event t (xc t) z) db p)
    (𝓝[<] (T z)) (𝓝 (ε*θ/d)) ∧
  (IsLocalMin T z → P db p = -(gamma*x.1 p)/(Wave.length x.2 * derivative e θ x))

theorem recover_cubic {R : State} {w : ℝ} (hB : 0 < B) (hw : w ≠ 0) (hp : R p = w) :
    let H := (B^((1:ℝ)/3))⁻¹ • R
    H p ≠ 0 ∧ B = (w / H p)^3 := by
  intro H
  let s := B^((1:ℝ)/3)
  have hs : s ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have eq : H p = s⁻¹ * w := by
    change (s⁻¹ • R) p = _
    rw [PiLp.smul_apply,smul_eq_mul,hp]
  rw [eq]
  refine ⟨mul_ne_zero (inv_ne_zero hs) hw,?_⟩
  have scale : w/(s⁻¹*w) = s := by
    rw [div_eq_iff (mul_ne_zero (inv_ne_zero hs) hw),← mul_assoc,mul_inv_cancel₀ hs,one_mul]
  rw [scale]
  unfold s
  rw [← Real.rpow_mul_natCast hB.le]
  norm_num

theorem contact_law {xc : ℝ → ℝ} {Z : PressureWord.Q} {D : X →L[ℝ] PressureWord.Q}
    (hb : β ∈ fields) (he : 0 < ε) (uniform : UniformBounds C A)
    (hc : (b,c) ∈ C) (row : e.ℓ = Pressure.row (gauge i β))
    (hd : 0 < -(D et).2.1.1) (hB : 0 < B)
    (tr : BranchTrace e v i b.w b.k ε c.trace c.ray c.modulus t₀ T (Y z) z B Z (D ea).1)
    (grad : BranchGradient e v i b.w b.k ε c.lower c.upper c.drift t₀ (T z) (Y z) z xc)
    (law : BranchCoefficient e (background β) (gauge i β) v i b.M ε T Y z xc Z D) :
    ContactLaw v i e A β ε t₀ T Y z xc (pressureArgs Z) (D ea).1 (-(D et).2.1.1) B := by
  let d := -(D et).2.1.1
  let θ := gauge i β
  let x := pressureArgs Z
  let P := residue e θ x (angularGradient T z)
  have pole := law.pole he (gauge_ne i hb) row
  have values := pole
  have trace := uniform.trace hc hb he row tr
  have gradient := uniform.gradient hc he row grad
  obtain ⟨_,_,col,amp,_,_,safe,reg,fam,lo,_,_,gen,_,lim,first⟩ := law
  obtain ⟨_,nz,line,span⟩ := residue_rank safe fam lo gen
  obtain ⟨_,press,_,_,_,_,_,_,_,_,_,_,axis,_⟩ := values
  obtain ⟨nonzero,restore⟩ := recover_cubic hB (mul_ne_zero he.ne' (gauge_ne i hb)) press
  have entry : P db p = ε*θ / d := by
    rw [eq_div_iff hd.ne',mul_comm]
    have proj := congrArg (fun w : State => w p) axis
    exact proj.trans press
  have scalar : Tendsto (fun t => (T z-t) * fderiv ℝ v.sol (event t (xc t) z) db p)
      (𝓝[<] (T z)) (𝓝 (P db p)) :=
    (coord p).continuous.continuousAt.tendsto.comp (lim.eval_const db)
  refine ⟨trace,gradient,trace.sharp uniform.large he,pole,
    reg,col,amp,nonzero,restore,nz,entry,line,span,?_,?_⟩
  · exact entry ▸ scalar
  · intro hmin
    exact tendsto_nhds_unique scalar (first hmin).2

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.recover_cubic
#print axioms MHDFourCusp.MHD.General.Comparison.contact_law


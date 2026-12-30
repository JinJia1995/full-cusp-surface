import MHDFourCusp.SmallFrozenScale

/-! Separate the only inverse-amplitude term seen by the central pairing. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp
open PressureRows (Eigen)
open scoped ContDiff
abbrev Out := State × PressureRows.Bundle
abbrev C := SmallFrozen.Coeff
abbrev Lines := Column.Dir (Fin 2) → Column.Data (Fin 2) State

def project : Rows →L[ℝ] Out :=
  ((ContinuousLinearMap.fst ℝ State (PressureRows.Bundle × PressureRows.Slopes)).prod
    ((ContinuousLinearMap.fst ℝ PressureRows.Bundle PressureRows.Slopes).comp
      (ContinuousLinearMap.snd ℝ State (PressureRows.Bundle × PressureRows.Slopes)))).comp
  ((ContinuousLinearMap.fst ℝ Block Block).comp (ContinuousLinearMap.snd ℝ ℝ (Block × Block)))

theorem project_apply (r : Rows) : project r = ((extract r).v, (extract r).compat) := rfl

def fixed (ε : ℝ) (c : C) : C := { (SmallFrozen.scaleCoeff ε c) with
  V := c.V, σ := ε⁻¹ * c.σ }

theorem regular_fixed {e : Eigen} {z : Q}
    (hr : (symbols e).RegularAt z) (ε : ℝ) : (symbols (e.scaled ε)).RegularAt z :=
  ⟨contDiffAt_const.smul hr.R, hr.Λ, hr.M, hr.D⟩

theorem sigma_fixed (e : Eigen) (z : Q) (ε : ℝ) :
    ((symbols (e.scaled ε)).coeff z).σ = ε⁻¹ * ((symbols e).coeff z).σ := by
  rw [Normal.Symbols.coeff_σ, Normal.Symbols.coeff_σ]
  let v := (symbols e).M (Normal.Symbols.uk z) z.2.2.1 +
    ∑ i, (symbols e).D i z.1 (z.2.2.2 i)
  change -(ε⁻¹ * e.ℓ v) = ε⁻¹ * (-e.ℓ v)
  ring

theorem coeff_fixed {e : Eigen} {z : Q} (hr : (symbols e).RegularAt z) (ε : ℝ) :
    (symbols (e.scaled ε)).coeff z = fixed ε ((symbols e).coeff z) := by
  have h : ((symbols (e.scaled ε)).coeff z).Ri =
      ε • ((symbols e).coeff z).Ri := by
    funext i
    calc
      _ = ((symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε z)).Ri i := rfl
      _ = _ := by rw [Normal.Symbols.coeff_Ri, SmallFrozen.vector_scale hr]; rfl
  unfold fixed SmallFrozen.scaleCoeff
  dsimp only
  rw [← h, ← sigma_fixed e z ε]
  rfl

private theorem s_fixed (ε : ℝ) (c : C) (w : Column.Data (Fin 2) State) :
    (fixed ε c).s w = ε⁻¹ * c.s w := by
  simp only [fixed, SmallFrozen.scaleCoeff, Column.Coeff.s, Column.Coeff.C_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

def bad (c : C) (w : Lines) : Out := ((c.J * c.σ) • (w .a).v, 0)
def base (c : C) (w : Lines) : Out :=
  (c.J • (w .t).v + c.M (w .a).v + c.J • (∑ i, c.D i (w (.y i)).v) +
    c.s (w .a) • c.R - c.J • (∑ i, c.s (w (.y i)) • c.Ri i),
    fun i => (w .a).w i - c.J • (w (.y i)).v - (w (.y i)).j • c.V)
def positive (c : C) (w : Lines) : Out :=
  (∑ i, c.C i (∑ j, (w (.y i)).k j • c.Ri j),
    fun i => -(∑ j, (w (.y i)).k j • c.Ri j))

theorem principal_fixed {ε : ℝ} (he : ε ≠ 0) (c : C) (w : Lines) :
    let r := StripNorm.rowError (fixed ε c) w
    (r.v,r.compat) = base c w + ε • positive c w + ε⁻¹ • bad c w := by
  have hc (i : Fin 2) : (fixed ε c).C i = c.C i := rfl
  have hcancel (a : ℝ) (v : State) : (ε⁻¹ * a) • ε • v = a • v := by
    rw [smul_smul, mul_right_comm, inv_mul_cancel₀ he, one_mul]
  have move (a : ℝ) (v : State) : a • ε • v = ε • a • v := smul_comm _ _ _
  dsimp only
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, base, positive, bad, StripNorm.rowError,
      Column.Coeff.along, s_fixed, hc]
    simp only [fixed, SmallFrozen.scaleCoeff, Pi.smul_apply,
      hcancel, move, map_smul, ← Finset.smul_sum, smul_add, smul_smul]
    simp only [← smul_smul, ← Finset.smul_sum, map_smul]
    module
  · funext i
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_zero, add_zero, base, positive, bad, StripNorm.rowError, fixed,
      SmallFrozen.scaleCoeff, ← Finset.smul_sum, smul_neg, move]
    abel


theorem operator_fixed {e : Eigen} {z : Q} (hr : (symbols e).RegularAt z)
    {ε : ℝ} (he : ε ≠ 0) (v : Grad Q) :
    project (operator (e.scaled ε) z v) =
      base ( (symbols e).coeff z) (fun j => StripNorm.column (v (index j))) +
      ε • positive ((symbols e).coeff z) (fun j => StripNorm.column (v (index j))) +
      ε⁻¹ • bad ((symbols e).coeff z) (fun j => StripNorm.column (v (index j))) := by
  rw [project_apply, operator_apply, extract_assemble, coeff_fixed hr ε]
  exact principal_fixed he _ _

abbrev Model := SmallFrozen.Model

def fixedModel (ε : ℝ) (m : Model) : Model :=
  { (SmallFrozen.scaleModel ε m) with W := m.W }

theorem model_fixed {e : Eigen} {z : Q} (hr : (symbols e).RegularAt z) (ε : ℝ) :
    (symbols (e.scaled ε)).model z = fixedModel ε ((symbols e).model z) := by
  have h (v : State) : ((symbols (e.scaled ε)).model z).RU v =
      ε • ((symbols e).model z).RU v := by
    calc
      _ = ((symbols (e.scaled ε)).model (SmallFrozen.scaleQ ε z)).RU v := rfl
      _ = _ := by rw [Normal.Symbols.model_RU, SmallFrozen.vector_scale hr]; rfl
  have hh : ((symbols (e.scaled ε)).model z).RU = ε • ((symbols e).model z).RU :=
    ContinuousLinearMap.ext h
  unfold fixedModel SmallFrozen.scaleModel
  rw [← hh]
  rfl

private theorem sigmaU_fixed (ε : ℝ) (c : C) (m : Model) (w : State) :
    Normal.sigmaU (fixed ε c) (fixedModel ε m) w = ε⁻¹ * Normal.sigmaU c m w := by
  simp [Normal.sigmaU, fixed, fixedModel, SmallFrozen.scaleCoeff, SmallFrozen.scaleModel, mul_neg] <;> ring

def stretch (c : C) (m : Model) (w : State) : State :=
  m.L w • c.V + m.MU w c.V + ∑ i, m.DU i w (m.W i)

def force0 (c : C) (m : Model) : Out :=
  (-stretch c m (c.J • c.V) - Normal.sigmaU c m (c.J • c.V) • c.R +
    c.J • (∑ i, Normal.sigmaU c m (m.W i) • c.Ri i), 0)

def force1 (c : C) (m : Model) : Out :=
  (m.RU (c.M c.V + ∑ i, c.D i (m.W i)) -
    (∑ i, m.L (m.W i) • c.Ri i) - stretch c m c.R -
    (∑ i, c.D i (m.RU (m.W i))) - Normal.sigmaU c m c.R • c.R,
   fun i => m.RU (m.W i))



def projectedForce (c : C) (m : Model) : Out :=
  let F := c.R + c.J • c.V
  (Normal.sourceV c m - Normal.sigmaU c m F • c.R +
    c.J • (∑ i, Normal.sigmaU c m (m.W i) • c.Ri i),
   fun i => m.RU (m.W i))

theorem force_fixed {ε : ℝ} (he : ε ≠ 0) (c : C) (m : Model) :
    projectedForce (fixed ε c) (fixedModel ε m) = force0 c m + ε • force1 c m := by
  have sig (a b : State) : Normal.sigmaU c m (ε • a + b) =
      ε * Normal.sigmaU c m a + Normal.sigmaU c m b := by
    simp only [Normal.sigmaU, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, ← smul_add,
      smul_eq_mul]
    ring
  have hcancel (a : ℝ) (v : State) : (ε⁻¹ * a) • ε • v = a • v := by
    rw [smul_smul, mul_right_comm, inv_mul_cancel₀ he, one_mul]
  have move (a : ℝ) (v : State) : a • ε • v = ε • a • v := smul_comm _ _ _
  apply Prod.ext
  · simp only [projectedForce, force0, force1, stretch, Prod.fst_add, Prod.smul_fst,
      sigmaU_fixed]
    simp only [Normal.sourceV, fixed, fixedModel, SmallFrozen.scaleCoeff, SmallFrozen.scaleModel,
      Pi.smul_apply, sig, mul_add, inv_mul_cancel_left₀ he, add_smul, hcancel, ContinuousLinearMap.smul_apply, map_add, map_smul,
      ContinuousLinearMap.add_apply, Finset.sum_add_distrib, move, ← Finset.smul_sum,
      smul_add, smul_sub, smul_smul, add_smul, smul_eq_mul]
    have inv_c (x : ℝ) : ε * (ε⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ he, one_mul]
    simp only [inv_c, ← smul_smul, ← Finset.smul_sum]
    module
  · funext i
    simp [projectedForce, force0, force1, fixedModel, SmallFrozen.scaleModel]
theorem forcing_fixed {e : Eigen} {z : Q} (hr : (symbols e).RegularAt z)
    {ε : ℝ} (he : ε ≠ 0) :
    project (forcing (e.scaled ε) z) =
      force0 ((symbols e).coeff z) ((symbols e).model z) +
      ε • force1 ((symbols e).coeff z) ((symbols e).model z) := by
  rw [project_apply]
  change projectedForce ((symbols (e.scaled ε)).coeff z) ((symbols (e.scaled ε)).model z) = _
  rw [coeff_fixed hr ε, model_fixed hr ε]
  exact force_fixed he _ _

def vNormal : Grad Q →L[ℝ] State :=
  ((ContinuousLinearMap.fst ℝ State PressureRows.Bundle).comp
    ((ContinuousLinearMap.snd ℝ (Normal.Geometry (Fin 2)) H).comp
      (ContinuousLinearMap.snd ℝ State ((Normal.Geometry (Fin 2)) × H)))).comp
      (ContinuousLinearMap.proj normalIndex)

def badOp (e : Eigen) (z : Q) : Grad Q →L[ℝ] Out :=
  let c := (symbols e).coeff z
  (c.J * c.σ) • (vNormal.prod 0)

theorem badOp_apply (e : Eigen) (z : Q) (v : Grad Q) :
    badOp e z v = bad ((symbols e).coeff z)
      (fun j => StripNorm.column (v (index j))) := by
  let c := (symbols e).coeff z
  let w := (v normalIndex).2.2.1
  change (c.J*c.σ) • (w,(0:PressureRows.Bundle)) = ((c.J*c.σ) • w,0)
  exact Prod.ext rfl (smul_zero _)

def projectedOp (e : Eigen) (z : Q) : Grad Q →L[ℝ] Out :=
  project.comp (operator e z)

def regularOp (e : Eigen) (ε : ℝ) (z : Q) : Grad Q →L[ℝ] Out :=
  (2 - ε) • (projectedOp (e.scaled 1) z - badOp e z) +
    (ε - 1) • (projectedOp (e.scaled 2) z - (1/2 : ℝ) • badOp e z)

theorem projected_decomposition {e : Eigen} {z : Q} (hr : (symbols e).RegularAt z)
    {ε : ℝ} (he : ε ≠ 0) :
    projectedOp (e.scaled ε) z = regularOp e ε z + ε⁻¹ • badOp e z := by
  apply ContinuousLinearMap.ext
  intro v
  have hb : badOp e z v = bad ((symbols e).coeff z) (fun j =>
      StripNorm.column (v (index j))) := badOp_apply e z v
  unfold regularOp projectedOp
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rw [operator_fixed hr he, operator_fixed hr (by norm_num : (1:ℝ) ≠ 0),
    operator_fixed hr (by norm_num : (2:ℝ) ≠ 0), hb]
  norm_num <;> module

theorem badOp_smooth {e : Eigen} {z : Q} (hr : (symbols e).RegularAt z) :
    ContDiffAt ℝ ∞ (badOp e) z :=
  (hr.smooth.J.mul hr.smooth.σ).smul contDiffAt_const

theorem projectedOp_smooth {e : Eigen} {z : Q} (hr : (symbols e).RegularAt z) :
    ContDiffAt ℝ ∞ (projectedOp e) z := contDiffAt_const.clm_comp (op_smooth hr)

theorem regularOp_smooth {e : Eigen} {z : Q} (hr : (symbols e).RegularAt z) (ε : ℝ) :
    ContDiffAt ℝ ∞ (regularOp e ε) z := by
  have h₁ : (symbols (e.scaled 1)).RegularAt z := regular_fixed hr 1
  have h₂ : (symbols (e.scaled 2)).RegularAt z := regular_fixed hr 2
  exact (((projectedOp_smooth h₁).sub (badOp_smooth hr)).const_smul (2-ε)).add
    (((projectedOp_smooth h₂).sub ((badOp_smooth hr).const_smul (1/2))).const_smul (ε-1))

end MHDFourCusp.MHD.PressureWord.CoreProjection

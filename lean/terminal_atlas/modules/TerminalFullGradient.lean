import UniformPointwise

namespace Cusp.TerminalUpgrade

open Set Cusp.Normal Cusp.Frame Cusp.FromGraph

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {S : Q ι E → Cusp.LocalEnergy.Form E}
  {K : Set (Q ι E)} {M H : ℝ}

/-- At regular chart points, compactness in the recovered variables controls
all transverse physical gradients after multiplication by J. -/
theorem recovered_transverse_gradient (test : Cusp.StripNorm.UniformTest b S K M H)
    (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type*} (a : κ) (y : ι → κ)
      (p : E × (κ → E)), recover a y b p ∈ K → 0 < b.ℓ (p.2 a) →
      ∀ i, (b.ℓ (p.2 a))⁻¹ * ‖p.2 (y i)‖ ≤ C := by
  let FX := fun q : Q ι E => q.2.1.1 • q.2.2.1 + b.R (Symbols.uk q)
  let FY := fun q : Q ι E => fun i => q.2.1.1 • q.2.2.2 i - q.2.1.2 i • FX q
  have uk : Continuous (Symbols.uk (ι := ι) (E := E)) :=
    continuous_fst.prodMk continuous_snd.fst.snd
  have hR : ContinuousOn (fun q => b.R (Symbols.uk q)) K :=
    fun q hq => ((test.regular q hq).R.continuousAt.comp uk.continuousAt).continuousWithinAt
  have hFX : ContinuousOn FX K := (continuous_snd.fst.fst.smul continuous_snd.snd.fst).continuousOn.add hR
  have hFY : ContinuousOn FY K := by
    apply continuousOn_pi.mpr
    intro i
    have hi : Continuous fun q : Q ι E => q.2.2.2 i :=
      (continuous_apply i).comp continuous_snd.snd.snd
    have hk' : Continuous fun q : Q ι E => q.2.1.2 i :=
      (continuous_apply i).comp continuous_snd.fst.snd
    exact (continuous_snd.fst.fst.smul hi).continuousOn.sub (hk'.continuousOn.smul hFX)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hFY
  refine ⟨max 1 C,lt_max_of_lt_left one_pos,?_⟩
  intro κ a y p hq hpos i
  let q := recover a y b p
  have eqX : FX q = (b.ℓ (p.2 a))⁻¹ • p.2 a := by
    unfold FX q
    let R := b.R (p.1,entrySlope a y b p)
    change (b.ℓ (p.2 a))⁻¹ • (p.2 a - b.ℓ (p.2 a) • R) + R = _
    rw [smul_sub,inv_smul_smul₀ hpos.ne',sub_add_cancel]
  have eqY : FY q i = (b.ℓ (p.2 a))⁻¹ • p.2 (y i) := by
    unfold FY
    rw [eqX]
    change (b.ℓ (p.2 a))⁻¹ • (p.2 (y i) + entrySlope a y b p i • p.2 a) -
      entrySlope a y b p i • ((b.ℓ (p.2 a))⁻¹ • p.2 a) = _
    rw [smul_add, smul_smul, smul_smul, mul_comm (b.ℓ (p.2 a))⁻¹, add_sub_cancel_right]
  have hp : ‖FY q i‖ ≤ C := (norm_le_pi_norm (FY q) i).trans (hC q hq)
  rw [eqY,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)] at hp
  exact hp.trans (le_max_right _ _)

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.recovered_transverse_gradient

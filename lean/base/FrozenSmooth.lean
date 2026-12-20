import FrozenRows

/-!
# Smoothness with respect to the value and all first derivatives

The principal part is linear in the first derivatives. We use its
actual formula throughout, including the slope terms in s.
-/
namespace Cusp.StripNorm.Frozen
open Frame Normal Column Chain
open scoped ContDiff
noncomputable section

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Symbols ι E} {t a : κ} {y : ι → κ}

theorem forcing_smooth {z : Q ι E} (hb : b.RegularAt z) :
    ContDiffAt ℝ ∞ (forcing b) z := by
  have h := hb.smooth
  have hF := h.R.add (h.J.smul h.V)
  have ha : ContDiffAt ℝ ∞ (fun z => sigmaU (b.coeff z) (b.model z)
      ((b.coeff z).R + (b.coeff z).J • (b.coeff z).V)) z := by
    unfold sigmaU
    refine (h.ℓ.clm_apply (((h.MU.clm_apply hF).clm_apply h.V).add ?_)).neg
    exact ContDiffAt.sum fun i _ => ((h.DU i).clm_apply hF).clm_apply (h.W i)
  have hB := ContDiffAt.sum (s := Finset.univ) fun i _ => (h.sigmaU i).smul (h.Ri i)
  exact ((h.sourceV.sub (ha.smul h.R)).add (h.J.smul hB)).prodMk
    ((contDiffAt_pi.mpr fun i => h.RU.clm_apply (h.W i)).prodMk (contDiffAt_pi.mpr fun i =>
      (h.L.clm_apply (h.W i)).sub (h.J.mul (h.sigmaU i))))

variable [Fintype κ] {w : Site κ ι E}

theorem lift_smooth (hb : b.RegularAt w.1) :
    SmoothAt (fun u : Site κ ι E => b.coeff u.1) (fun u => b.model u.1) w := by
  have h := hb.smooth
  have hp : ContDiffAt ℝ ∞ (@Prod.fst (Q ι E) (κ → Q ι E)) w := contDiffAt_id.fst
  exact ⟨h.J.comp w hp,h.σ.comp w hp,fun i => (h.d i).comp w hp,h.M.comp w hp,
    fun i => (h.D i).comp w hp,h.R.comp w hp,fun i => (h.Ri i).comp w hp,
    h.V.comp w hp,h.ℓ.comp w hp,fun i => (h.W i).comp w hp,h.RU.comp w hp,
    h.L.comp w hp,h.MU.comp w hp,fun i => (h.DU i).comp w hp⟩

omit [DecidableEq ι] in
theorem slopes_smooth (t a : κ) (y : ι → κ) (w : Site κ ι E) (d : Dir ι) :
    ContDiffAt ℝ ∞ (fun u : Site κ ι E => u.2 (direction t a y d)) w :=
  contDiffAt_pi.mp (contDiffAt_id (x := w)).snd _

theorem scalar_smooth (hb : b.RegularAt w.1) (t a : κ) (y : ι → κ) (d : Dir ι) :
    ContDiffAt ℝ ∞ (fun u => (b.coeff u.1).s (slopes t a y u d)) w := by
  have h := lift_smooth hb
  have v := slopes_smooth t a y w d
  have hi (i : ι) := contDiffAt_pi.mp v.snd.fst.snd i
  have hw (i : ι) := contDiffAt_pi.mp v.snd.snd.snd i
  unfold Coeff.s
  refine ContDiffAt.sub (ContDiffAt.sum fun i _ => ?_) (h.ℓ.clm_apply
    ((h.M.clm_apply v.snd.snd.fst).add (ContDiffAt.sum fun i _ => (h.D i).clm_apply (hw i))))
  exact (h.ℓ.clm_apply ((h.transverse i).clm_apply h.V)).mul (hi i)

set_option maxHeartbeats 750000 in
theorem principal_smooth (hb : b.RegularAt w.1) (t a : κ) (y : ι → κ) :
    ContDiffAt ℝ ∞ (principal b t a y) w := by
  have h := lift_smooth hb
  have v := slopes_smooth t a y w
  have hv (d) := (v d).snd.snd.fst
  have hk (d) (i : ι) := contDiffAt_pi.mp (v d).snd.fst.snd i
  have hw (d) (i : ι) := contDiffAt_pi.mp (v d).snd.snd.snd i
  have hs := scalar_smooth hb t a y
  have hR (i : ι) : ContDiffAt ℝ ∞ (fun u =>
      ∑ j, (slopes t a y u (.y i)).k j • (b.coeff u.1).Ri j) w :=
    ContDiffAt.sum fun j _ => (hk (.y i) j).smul (h.Ri j)
  unfold principal rowError Coeff.D₀ Coeff.along
  dsimp only
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk (contDiffAt_pi.mpr ?_) (contDiffAt_pi.mpr ?_))
  · refine (((((h.J.smul ((hv .t).add (h.σ.smul (hv .a)))).add
      (h.M.clm_apply (hv .a))).add (h.J.smul ?_)).add ?_).add
      ((hs .a).smul h.R)).sub (h.J.smul ?_)
    · exact ContDiffAt.sum fun i _ => (h.D i).clm_apply (hv (.y i))
    · exact ContDiffAt.sum fun i _ => (h.transverse i).clm_apply (hR i)
    · exact ContDiffAt.sum fun i _ => (hs (.y i)).smul (h.Ri i)
  · intro i
    exact (((hw .a i).sub (h.J.smul (hv (.y i)))).sub (hR i)).sub
      ((v (.y i)).snd.fst.fst.smul h.V)
  · intro i
    exact (((hk .t i).add (h.σ.smul (hk .a i))).sub
      (ContDiffAt.sum fun j _ => (h.d j).smul (hk (.y j) i))).add (h.J.mul (hs (.y i)))

theorem residual_smooth (hb : b.RegularAt w.1) (t a : κ) (y : ι → κ) :
    ContDiffAt ℝ ∞ (residual b t a y) w :=
  ((forcing_smooth hb).comp w contDiffAt_id.fst).sub (principal_smooth hb t a y)

theorem linear_formula (hb : b.RegularAt w.1) (t a : κ) (y : ι → κ)
    (v : State ι E) :
    linear b t a y w v = fderiv ℝ (forcing b) w.1 (embed ι E v) -
      fderiv ℝ (principal b t a y) w ((0,0,v),0) := by
  have h := (forcing_smooth hb).differentiableAt (by simp)
  have hp := (principal_smooth hb t a y).differentiableAt (by simp)
  let π := ContinuousLinearMap.fst ℝ (Q ι E) (κ → Q ι E)
  have hd := (h.hasFDerivAt.comp w π.hasFDerivAt).sub hp.hasFDerivAt
  rw [linear_apply, show fderiv ℝ (residual b t a y) w = _ from hd.fderiv]
  rfl

end
end Cusp.StripNorm.Frozen

import CellIntegration
import Cell
import SlabDensity
import GeoDivergence
import EntryTransfer
import LocalEnergy
import EntryJacobian
import RayEmbedding
import Continuation

/-!
# The regular flux on a whole cell

Opposite faces carry equal normal components. We integrate all spatial
derivatives at once, in the coordinates of the cell.
-/
namespace Cusp.Reg
open Strip MeasureTheory Set Chain StripNorm
open scoped ContDiff
noncomputable section

variable {n : ℕ} {lo up : Point n} {D κ : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {e : κ → D} {σ : Fin (n+1) → κ} {L : Point n →L[ℝ] D} {o : D}
    {X : Icc lo up → D} {F : Fin (n+1) → D → ℝ}

theorem flux_zero (h : lo ≤ up) (hX : ∀ z, X z = o + L z.val)
    (hL : ∀ j, L (Pi.single j 1) = e (σ j))
    (hf : ∀ j z, ContDiffAt ℝ 1 (F j) (X z))
    (hp : ∀ j z v, cellPair lo up j z v → F j (X z) = F j (X v)) :
    (∫ z, ∑ j, directional e (σ j) (F j) (X z) ∂Cell.cellVolume lo up) = 0 := by
  let V := fun x : Point n => o + L x
  let P := fun x : Point n => fun j => F j (V x)
  let DP := fun x => ContinuousLinearMap.pi (fun j => (fderiv ℝ (F j) (V x)).comp L)
  have hV (x) : HasFDerivAt V L x := L.hasFDerivAt.const_add _
  have hreg (j) (x) (hx : x ∈ Icc lo up) : ContDiffAt ℝ 1 (F j) (V x) := by
    have hs := hf j ⟨x,hx⟩
    rw [hX] at hs
    exact hs
  have hP (x) (hx : x ∈ Icc lo up) : HasFDerivAt P (DP x) x := by
    apply hasFDerivAt_pi.mpr
    intro j
    exact ((hreg j x hx).differentiableAt le_rfl).hasFDerivAt.comp x (hV x)
  have hc : ContinuousOn (fun x => divergence (DP x)) (Icc lo up) := by
    unfold divergence
    apply continuousOn_finset_sum
    intro j _ x hx
    have hdf : ContinuousAt (fun z => fderiv ℝ (F j) z (L (Pi.single j 1))) (V x) :=
      (((hreg j x hx).fderiv_right (m := 0) (by simp)).clm_apply
        (contDiffAt_const (c := L (Pi.single j 1)))).continuousAt
    exact (hdf.comp (hV x).continuousAt).continuousWithinAt
  have hb : ∀ i : Fin (n+1), ∀ y ∈ Icc (lo ∘ i.succAbove) (up ∘ i.succAbove),
      P (i.insertNth (up i) y) i = P (i.insertNth (lo i) y) i := by
    intro i y hy
    have eq := hp i _ _ (cellPair_faces h i y hy)
    rw [hX,hX] at eq
    exact eq.symm
  have hd := integral_divergence_zero h hP (hc.integrableOn_compact isCompact_Icc) hb
  rw [← integral_subtype_comap measurableSet_Icc (fun x => divergence (DP x))] at hd
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall ?_)) hd
  intro z
  change (∑ j, fderiv ℝ (F j) (X z) (e (σ j))) = _
  rw [hX]
  unfold divergence
  apply Finset.sum_congr rfl
  intro j _
  rw [← hL j]
  rfl

end
end Cusp.Reg

/-!
# Integration of a local energy inequality on a regular cell

A vanishing integral of the spatial divergence leaves a scalar
differential inequality. Multiplying by exp(C (b - t)) gives a
nonincreasing function with a weight at least one up to time b.
Only the values and first derivatives on the closed slab are used.
-/
namespace Cusp.Reg
open Strip MeasureTheory Set Chain

variable {a b C : ℝ}

theorem regular_mass_growth {u : ℝ → ℝ} (hC : 0 ≤ C)
    (hu : ContinuousOn u (Icc a b)) (h0 : ∀ s ∈ Icc a b, 0 ≤ u s)
    (hd : ∀ r ∈ Ico a b, ∃ d, HasDerivWithinAt u d (Ici r) r ∧ d ≤ C * u r)
    (s : ℝ) (hs : s ∈ Icc a b) :
    u s ≤ Real.exp (C * (b-a)) * u a := by
  let w := fun r : ℝ => C * (b-r)
  have hw : Continuous w := continuous_const.mul (continuous_const.sub continuous_id)
  have hdec := Time.nonincrease hs.1
    (hw.rexp.continuousOn.mul (hu.mono (Icc_subset_Icc_right hs.2))) (by
      intro r hr
      obtain ⟨d,du,hd'⟩ := hd r ⟨hr.1,hr.2.trans_le hs.2⟩
      have dw : HasDerivWithinAt w (-C) (Ici r) r := by
        simpa only [w,mul_neg,mul_one] using
          (((hasDerivAt_id' r).const_sub b).const_mul C).hasDerivWithinAt (s := Ici r)
      refine ⟨_,dw.exp.mul du,?_⟩
      rw [mul_assoc, ← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith only [hd']))
  have hp : 0 ≤ w s := mul_nonneg hC (sub_nonneg.mpr hs.2)
  exact (le_mul_of_one_le_left (h0 s hs) (Real.one_le_exp hp)).trans hdec

variable {n : ℕ} {lo up : Point n} {κ D : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {E : D → ℝ} {F : Fin (n+1) → D → ℝ} {X : ℝ → Icc lo up → D}
  {e : κ → D} {t : κ} {σ : Fin (n+1) → κ}

theorem energy_integral
    (hE : ∀ s ∈ Icc a b, ∀ z, ContDiffAt ℝ 1 E (X s z))
    (hF : ∀ s ∈ Icc a b, ∀ j z, ContDiffAt ℝ 1 (F j) (X s z))
    (hX : Continuous (Function.uncurry X))
    (hvel : ∀ s ∈ Ico a b, ∀ z, HasDerivAt (fun r => X r z) (e t) s)
    (hdiv : ∀ s ∈ Ico a b, (∫ z, ∑ j, directional e (σ j) (F j) (X s z)
      ∂Cell.cellVolume lo up) = 0)
    (hpt : ∀ s ∈ Ico a b, ∀ z, directional e t E (X s z) +
      (∑ j, directional e (σ j) (F j) (X s z)) ≤ C * E (X s z))
    (hC : 0 ≤ C) (h0 : ∀ s ∈ Icc a b, ∀ z, 0 ≤ E (X s z))
    (s : ℝ) (hs : s ∈ Icc a b) :
    (∫ z, E (X s z) ∂Cell.cellVolume lo up) ≤
      Real.exp (C * (b-a)) * ∫ z, E (X a z) ∂Cell.cellVolume lo up := by
  have hab := hs.1.trans hs.2
  let m := Cell.cellVolume lo up
  have hχ : Continuous (fun _ : Icc lo up => (1 : ℝ)) := continuous_const
  let d := Spatial.Density.ofChart hab hX hvel hE hχ
  have val (r : ℝ) (hr : r ∈ Icc a b) (z) : d.val r z = E (X r z) := by
    simpa only [one_pow,one_mul] using Spatial.Density.ofChart_val hab hX hvel hE hχ hr z
  have rate (r : ℝ) (hr : r ∈ Icc a b) (z) :
      d.rate r z = directional e t E (X r z) := by
    simpa only [one_pow,one_mul,directional] using
      Spatial.Density.ofChart_rate hab hX hvel hE hχ hr z
  have mass (r : ℝ) (hr : r ∈ Icc a b) :
      Spatial.Density.mass m d r = ∫ z, E (X r z) ∂m := by
    unfold Spatial.Density.mass
    rw [show d.val r = (fun z => E (X r z)) from funext (val r hr)]
  have pos (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ Spatial.Density.mass m d r := by
    rw [mass r hr]
    exact integral_nonneg (h0 r hr)
  have bound (r : ℝ) (hr : r ∈ Ico a b) :
      Spatial.Density.change m d r ≤ C * Spatial.Density.mass m d r := by
    have hm := Ico_subset_Icc_self hr
    have hx : Continuous (X r) := hX.comp (continuous_const.prodMk continuous_id)
    let flux := fun z => ∑ j, directional e (σ j) (F j) (X r z)
    have hi : Integrable flux m := Spatial.integrable_slice m
      (continuous_finset_sum Finset.univ fun j _ =>
        StripNorm.directional_continuous_chart e (σ j) hx (hF r hm j))
    have h : (∫ z, d.rate r z + flux z ∂m) ≤ ∫ z, C * d.val r z ∂m := by
      refine integral_mono ((Spatial.Density.int_rate m d r).add hi)
        ((Spatial.Density.int_val m d r).const_mul C) ?_
      intro z
      change d.rate r z + flux z ≤ C * d.val r z
      rw [rate r hm,val r hm]
      exact hpt r hr z
    have hz : (∫ z, flux z ∂m) = 0 := hdiv r hr
    rw [integral_add (Spatial.Density.int_rate m d r) hi,hz,add_zero,integral_const_mul] at h
    exact h
  have result := regular_mass_growth hC (Spatial.Density.mass_cont m d).continuousOn pos
    (fun r hr => ⟨_,Spatial.Density.mass_right m d hr,bound r hr⟩) s hs
  rw [mass s hs,mass a (left_mem_Icc.mpr hab)] at result
  exact result

end Cusp.Reg

/-!
# The flux of the difference on opposite faces

On an exterior pair the two fields agree near each face. On a periodic
pair translation preserves each field. Either condition identifies
the quadratic flux at every order, with no derivative data prescribed
on the faces.
-/
namespace Cusp.Reg
open Filter Set Strip Chain
open scoped ContDiff Topology
noncomputable section

variable {D E κ : Type*} [NormedAddCommGroup D] {n : ℕ} {lo up : Point n}

def Faces (X : Icc lo up → D) (u v : D → E) : Prop :=
  ∀ j z w, StripNorm.cellPair lo up j z w →
    ((u =ᶠ[𝓝 (X z)] v) ∧ (u =ᶠ[𝓝 (X w)] v)) ∨
    (Function.Periodic u (X w - X z) ∧ Function.Periodic v (X w - X z))

variable [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Icc lo up → D} {u v : D → E}

theorem Faces.trace (h : Faces X u v) (e : κ → D) (j : Fin (n+1)) (z w : Icc lo up)
    (hw : StripNorm.cellPair lo up j z w) (A : E → LocalEnergy.Form E) (α : List κ) :
    A (u (X z)) (mixed e α (u-v) (X z)) (mixed e α (u-v) (X z)) =
      A (u (X w)) (mixed e α (u-v) (X w)) (mixed e α (u-v) (X w)) := by
  rcases h j z w hw with ⟨hz,hw'⟩ | ⟨hu,hv⟩
  · have vanishes (x : D) (he : u =ᶠ[𝓝 x] v) : mixed e α (u-v) x = 0 := by
      have he' : u-v =ᶠ[𝓝 x] (0 : D → E) := he.mono fun _ h' => sub_eq_zero.mpr h'
      have h₀ : ContDiff ℝ ∞ (0 : D → E) := contDiff_const
      have hz₀ : mixed e α (0 : D → E) = 0 := by
        simpa only [sub_self] using mixed_sub e α h₀ h₀
      rw [(Germ.mixed_eventuallyEq e α he').eq_of_nhds, hz₀]
      rfl
    rw [vanishes _ hz, vanishes _ hw', map_zero, map_zero]
  · let p := X w - X z
    have hp : X z + p = X w := by unfold p; abel
    have eq : u-v = fun x => (u-v) (x+p) := by
      funext x
      exact (congrArg₂ (· - ·) (hu x) (hv x)).symm
    have hd : mixed e α (u-v) (X z) = mixed e α (u-v) (X z + p) :=
      congrFun ((congrArg (mixed e α) eq).trans (StripNorm.mixed_translate e α (u-v) p)) (X z)
    rw [hp] at hd
    have hv₀ : u (X z + p) = u (X z) := hu _
    rw [hp] at hv₀
    rw [hd,hv₀]

end
end Cusp.Reg

/-!
# The comparison region inside a physical cell

The spatial density is continuous and nonnegative. Its integral on a
moving image is therefore bounded by the energy on any containing cell.
-/
namespace Cusp.Reg
open Strip Entry MeasureTheory Set
open scoped ContDiff
noncomputable section

variable {D : Type*} {E κ : Type} [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem spatial_cont (e : κ → D) (t : κ) (N : ℕ) {U V : D → E}
    (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V) :
    Continuous (spatialDensity e t N U V) := by
  unfold spatialDensity
  exact continuous_finset_sum _ fun α _ =>
    (((Composition.smooth e α hu).continuous.sub (Composition.smooth e α hv).continuous).norm.pow 2)

theorem mass_subset {n : ℕ} {lo up b c : Point n} {t : κ} {e : κ → D} {N : ℕ}
    {k : Fin (n+1)} {o : D} {L : Point n →L[ℝ] D} {l : D →L[ℝ] ℝ} {S : Set (Icc lo up)}
    {Φ : D → ℝ} {U V : D → E} (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V)
    (inside : sliceMap k o L l Φ '' (Subtype.val '' S) ⊆ Icc b c) :
    physicalMass e t N k o L l S Φ U V ≤
      ∫ z, spatialDensity e t N U V (o + L z.val) ∂Cell.cellVolume b c := by
  let G := fun z => spatialDensity e t N U V (o + L z)
  have hc : Continuous G := (spatial_cont e t N hu hv).comp (continuous_const.add L.continuous)
  unfold physicalMass Cell.cellVolume
  rw [integral_subtype_comap measurableSet_Icc G]
  exact setIntegral_mono_set hc.integrableOn_Icc
    (ae_of_all _ (fun z => spatialDensity_nonneg e t N U V (o + L z))) inside.eventuallyLE

end
end Cusp.Reg

/-!
# Control of the low spatial derivatives on the regular cell

Apply the same embedding to every spatial derivative of the difference.
The concatenation of the two spatial words has length at most N+1,
so its square already occurs in the physical energy density.
-/
namespace Cusp.Reg
open Strip MeasureTheory Set Chain
open scoped ContDiff

variable {D : Type*} {κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [DecidableEq κ] [Fintype κ] {n K N : ℕ} {lo up : Point n}

theorem low_uniform (h : ∀ i, lo i < up i) (L : Point n →L[ℝ] D)
    (e : κ → D) (t : κ) (σ : Fin (n+1) → κ)
    (hσ : ∀ j, σ j ≠ t) (hL : ∀ j, L (Pi.single j 1) = e (σ j))
    (hN : K + Weights.sob (n+1) ≤ N) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (o : D) (u v : D → E), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
    ∀ α : List κ, α.length ≤ K+1 → t ∉ α → ∀ z : Icc lo up,
      ‖mixed e α u (o + L z.val) - mixed e α v (o + L z.val)‖ ≤ A *
        Real.sqrt (∫ y, Entry.spatialDensity e t N u v (o + L y.val) ∂Cell.cellVolume lo up) := by
  obtain ⟨C,hC,embed⟩ := Cell.cell_embedding (F := E) h L e t σ hσ hL (n+1) le_rfl
  let B := Cell.spatialWords t (Weights.sob (n+1))
  refine ⟨C * B.card,mul_nonneg hC (Nat.cast_nonneg _),?_⟩
  intro o u v hu hv α ha ht z
  let m := Cell.cellVolume lo up
  let X := fun y : Icc lo up => o + L y.val
  let R := fun y => Entry.spatialDensity e t N u v (X y)
  have hX : Continuous X := continuous_const.add (L.continuous.comp continuous_subtype_val)
  have hR : Continuous R := continuous_finset_sum _ fun γ _ =>
    ((((Composition.smooth e γ hu).continuous.comp hX).sub
      ((Composition.smooth e γ hv).continuous.comp hX)).norm.pow 2)
  have each (β : List κ) (hb : β ∈ B) :
      Exchange.size m 1 (fun y => mixed e β (mixed e α (u-v)) (X y)) ≤
        Real.sqrt (∫ y, R y ∂m) := by
    obtain ⟨hlen,hn⟩ := Cell.mem_spatialWords.mp hb
    have hab : α ++ β ∈ Cell.spatialWords t (N+1) := by
      apply Cell.mem_spatialWords.mpr
      exact ⟨by rw [List.length_append]; omega,by simp [List.mem_append,ht,hn]⟩
    rw [← Embedding.mixed_append,Exchange.size]
    simp only [Pi.one_apply,one_mul]
    apply Real.sqrt_le_sqrt
    have hc := (Composition.smooth e (α ++ β) (hu.sub hv)).continuous.comp hX
    refine integral_mono (Spatial.integrable_slice m (hc.norm.pow 2))
      (Spatial.integrable_slice m hR) ?_
    intro y
    simp only [Function.comp_apply,mixed_sub e _ hu hv,Pi.sub_apply]
    exact Finset.single_le_sum (f := fun γ => ‖mixed e γ u (X y) - mixed e γ v (X y)‖^2)
      (fun _ _ => sq_nonneg _) hab
  have hs := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  rw [← Pi.sub_apply,← mixed_sub e α hu hv,mul_assoc]
  exact (embed o _ (Composition.smooth e α (hu.sub hv)) z).trans
    (mul_le_mul_of_nonneg_left hs hC)

end Cusp.Reg

/-!
# Excluding a first exit from the regular regime

A bound proved under an energy threshold on every closed prefix
propagates to the full interval. Only continuity on that interval
is required.
-/
namespace Cusp.Reg
open Set

theorem prevent_exit {f : ℝ → ℝ} {a b C δ : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hδ : 0 < δ)
    (hi : f a < δ) (hsmall : C * f a < δ)
    (run : ∀ v ∈ Icc a b, (∀ s ∈ Icc a v, f s ≤ δ) → f v ≤ C * f a) :
    ∀ s ∈ Icc a b, f s ≤ C * f a := by
  have start : f a ≤ C * f a := by
    apply run a ⟨le_rfl,hab⟩
    intro s hs
    rw [le_antisymm hs.2 hs.1]
    exact hi.le
  have strict : ∀ v ∈ Icc a b, f v / δ - 1 < 0 := by
    refine Continuation.first_contact (g := fun v => f v / δ - 1)
      ((hf.div_const δ).sub continuousOn_const) ?_ ?_
    · exact sub_neg.mpr ((div_lt_one hδ).mpr (start.trans_lt hsmall))
    intro v hv hpre
    have improved := run v hv fun s hs => (div_le_one hδ).mp (sub_nonpos.mp (hpre s hs))
    exact sub_neg.mpr ((div_lt_one hδ).mpr (improved.trans_lt hsmall))
  intro v hv
  apply run v hv
  intro s hs
  exact (div_le_one hδ).mp (sub_nonpos.mp (strict s ⟨hs.1,hs.2.trans hv.2⟩).le)

end Cusp.Reg

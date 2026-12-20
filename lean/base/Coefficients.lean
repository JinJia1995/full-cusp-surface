import SmoothSolve
import Frame

/-!
# Coefficients from the state and slope variables

Write z = (U,(J,K),(V,W)). The eigenvector, speed and normal matrix
depend on (U,K). The transverse matrices depend only on U. All partial
derivatives below use the Fréchet derivative of one of these functions.
The smoothness statements are local at a single value of z.
-/

namespace Cusp.Normal

open Cusp.Column Cusp.Frame
open scoped ContDiff Topology
noncomputable section

/-- The original symbols and the fixed labelling functional. -/
structure Symbols (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  R : E × (ι → ℝ) → E
  Λ : E × (ι → ℝ) → ℝ
  M : E × (ι → ℝ) → E →L[ℝ] E
  D : ι → E → E →L[ℝ] E
  ℓ : E →L[ℝ] ℝ

namespace Symbols

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The common argument of R, Λ and M. -/
def uk (z : Q ι E) : E × (ι → ℝ) := (z.1, z.2.1.2)

variable [Fintype ι]

/-- Assumptions only on the primitive functions, at their own arguments. -/
structure RegularAt (s : Symbols ι E) (z : Q ι E) : Prop where
  R : ContDiffAt ℝ ∞ s.R (uk z)
  Λ : ContDiffAt ℝ ∞ s.Λ (uk z)
  M : ContDiffAt ℝ ∞ s.M (uk z)
  D : ∀ i, ContDiffAt ℝ ∞ (s.D i) z.1

/-- The inclusion of a state variation leaves K fixed. -/
def model (s : Symbols ι E) (z : Q ι E) : Model ι E where
  W := z.2.2.2
  RU := (fderiv ℝ s.R (uk z)).comp (ContinuousLinearMap.inl ℝ E (ι → ℝ))
  L := (fderiv ℝ s.Λ (uk z)).comp (ContinuousLinearMap.inl ℝ E (ι → ℝ))
  MU := (fderiv ℝ s.M (uk z)).comp (ContinuousLinearMap.inl ℝ E (ι → ℝ))
  DU i := fderiv ℝ (s.D i) z.1

section ModelIdentities
omit [Fintype ι]

theorem model_W (s : Symbols ι E) (z : Q ι E) : (s.model z).W = z.2.2.2 := rfl

theorem model_RU (s : Symbols ι E) (z : Q ι E) (v : E) :
    (s.model z).RU v = fderiv ℝ s.R (uk z) (v, 0) := rfl

theorem model_L (s : Symbols ι E) (z : Q ι E) (v : E) :
    (s.model z).L v = fderiv ℝ s.Λ (uk z) (v, 0) := rfl

theorem model_MU (s : Symbols ι E) (z : Q ι E) (v : E) :
    (s.model z).MU v = fderiv ℝ s.M (uk z) (v, 0) := rfl

theorem model_DU (s : Symbols ι E) (z : Q ι E) (i : ι) (v : E) :
    (s.model z).DU i v = fderiv ℝ (s.D i) z.1 v := rfl

end ModelIdentities

variable {s : Symbols ι E} {z : Q ι E}

/-- Local normalization implies that every first variation of the
polarization belongs to the fixed label hyperplane. -/
theorem RegularAt.label_derivative (h : s.RegularAt z)
    (hn : ∀ᶠ p in 𝓝 (uk z), s.ℓ (s.R p) = 1) (v : E × (ι → ℝ)) :
    s.ℓ (fderiv ℝ s.R (uk z) v) = 0 := by
  have he : s.ℓ ∘ s.R =ᶠ[𝓝 (uk z)] fun _ => (1 : ℝ) := hn
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ s.ℓ.differentiableAt (h.R.differentiableAt (by simp)),
    s.ℓ.fderiv, fderiv_const] at hd
  exact DFunLike.congr_fun hd v

theorem RegularAt.label_RU (h : s.RegularAt z)
    (hn : ∀ᶠ p in 𝓝 (uk z), s.ℓ (s.R p) = 1) (v : E) :
    s.ℓ ((s.model z).RU v) = 0 :=
  h.label_derivative hn (v, 0)

variable [DecidableEq ι]

/-- Direction i in the slope coordinates, leaving U fixed. -/
def slopeDirection (E : Type*) [NormedAddCommGroup E] (i : ι) : E × (ι → ℝ) :=
  (0, Pi.single i 1)

/-- The coefficients used in the unprojected and solved equations. -/
def coeff (s : Symbols ι E) (z : Q ι E) : Coeff ι E where
  J := z.2.1.1
  σ := -s.ℓ (s.M (uk z) z.2.2.1 + ∑ i, s.D i z.1 (z.2.2.2 i))
  d i := fderiv ℝ s.Λ (uk z) (slopeDirection E i)
  M := s.M (uk z)
  D i := s.D i z.1
  R := s.R (uk z)
  Ri i := fderiv ℝ s.R (uk z) (slopeDirection E i)
  V := z.2.2.1
  ℓ := s.ℓ

theorem coeff_J (s : Symbols ι E) (z : Q ι E) : (s.coeff z).J = z.2.1.1 := rfl

theorem coeff_V (s : Symbols ι E) (z : Q ι E) : (s.coeff z).V = z.2.2.1 := rfl

theorem coeff_σ (s : Symbols ι E) (z : Q ι E) :
    (s.coeff z).σ = -s.ℓ (s.M (uk z) z.2.2.1 + ∑ i, s.D i z.1 (z.2.2.2 i)) := rfl

theorem coeff_d (s : Symbols ι E) (z : Q ι E) (i : ι) :
    (s.coeff z).d i = fderiv ℝ s.Λ (uk z) (0, Pi.single i 1) := rfl

theorem coeff_Ri (s : Symbols ι E) (z : Q ι E) (i : ι) :
    (s.coeff z).Ri i = fderiv ℝ s.R (uk z) (0, Pi.single i 1) := rfl

theorem RegularAt.label_Ri (h : s.RegularAt z)
    (hn : ∀ᶠ p in 𝓝 (uk z), s.ℓ (s.R p) = 1) (i : ι) :
    (s.coeff z).ℓ ((s.coeff z).Ri i) = 0 :=
  h.label_derivative hn (slopeDirection E i)

/-- A single pointwise hypothesis on each primitive function supplies
all fourteen coefficient regularity fields used by the normal solve.
The value of the spacing is unrestricted. -/
theorem RegularAt.smooth (h : s.RegularAt z) : SmoothAt s.coeff s.model z := by
  have hid : ContDiffAt ℝ ∞ (fun y : Q ι E => y) z := contDiffAt_id
  have hu : ContDiffAt ℝ ∞ (fun y : Q ι E => y.1) z := hid.fst
  have hp : ContDiffAt ℝ ∞ uk z := hu.prodMk hid.snd.fst.snd
  have hv : ContDiffAt ℝ ∞ (fun y : Q ι E => y.2.2.1) z := hid.snd.snd.fst
  have hw (i : ι) : ContDiffAt ℝ ∞ (fun y : Q ι E => y.2.2.2 i) z :=
    contDiffAt_pi.mp hid.snd.snd.snd i
  have hr := (h.R.fderiv_right (m := ∞) (by simp)).comp z hp
  have hl := (h.Λ.fderiv_right (m := ∞) (by simp)).comp z hp
  have hm := (h.M.fderiv_right (m := ∞) (by simp)).comp z hp
  have hs : ContDiffAt ℝ ∞ (fun y : Q ι E =>
      s.M (uk y) y.2.2.1 + ∑ i, s.D i y.1 (y.2.2.2 i)) z :=
    ((h.M.comp z hp).clm_apply hv).add
      (ContDiffAt.sum fun i _ => ((h.D i).comp z hu).clm_apply (hw i))
  exact ⟨hid.snd.fst.fst, (s.ℓ.contDiff.contDiffAt.comp z hs).neg,
    fun i => hl.clm_apply (contDiffAt_const (c := slopeDirection E i)),
    h.M.comp z hp, fun i => (h.D i).comp z hu, h.R.comp z hp,
    fun i => hr.clm_apply (contDiffAt_const (c := slopeDirection E i)), hv,
    contDiffAt_const (c := s.ℓ), hw,
    hr.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inl ℝ E (ι → ℝ))),
    hl.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inl ℝ E (ι → ℝ))),
    hm.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inl ℝ E (ι → ℝ))),
    fun i => ((h.D i).fderiv_right (m := ∞) (by simp)).comp z hu⟩

end Symbols
end
end Cusp.Normal

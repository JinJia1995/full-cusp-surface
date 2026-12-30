import MHDFourCusp.TiltedLowerActualMass

/-! In the lower balance keep the derivative of the spacing separate
from the derivatives of the forms. In particular the derivative of
the normal multiplier stays on the left as a nonnegative square. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy
open Cusp
open LocalEnergy (Form)

namespace Fields

def spacingForms (f : Fields) (p : Point) : Form State :=
  f.driftJ p • f.mass p + ∑ i : Fin 2, partialD (.y i) f.J p • f.AD i p

def regularForms (f : Fields) (p : Point) : Form State :=
  f.J p • (partialD .t f.mass p + f.σ p • partialD .a f.mass p +
    partialD .a f.σ p • f.mass p + ∑ i : Fin 2, partialD (.y i) (f.AD i) p) +
    partialD .a f.B p - f.m p • partialD .a f.Q p

end Fields

namespace Regular
variable {f : Fields} {p : Point}

private theorem scalar_form_rule (j : Dir) {a : Point → ℝ} {A : Point → Form State}
    (ha : DifferentiableAt ℝ a p) (hA : DifferentiableAt ℝ A p) :
    partialD j (fun x => a x • A x) p =
      a p • partialD j A p + partialD j a p • A p := by
  have h := ((along_line ha j).hasDerivAt.smul (F := Form State) (along_line hA j).hasDerivAt).deriv
  simpa only [partialD, LocalEnergy.sliceDeriv, line_zero] using h

private theorem scalar_product_rule (j : Dir) {a b : Point → ℝ}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    partialD j (fun x => a x * b x) p =
      partialD j a p * b p + a p * partialD j b p := by
  have h := ((along_line ha j).hasDerivAt.mul (along_line hb j).hasDerivAt).deriv
  simpa only [partialD, LocalEnergy.sliceDeriv, line_zero] using h

private theorem form_add_rule (j : Dir) {A B : Point → Form State}
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) :
    partialD j (fun x => A x + B x) p = partialD j A p + partialD j B p := by
  have h := ((along_line (F := A) hA j).hasDerivAt.add (along_line (F := B) hB j).hasDerivAt).deriv
  simpa only [partialD, LocalEnergy.sliceDeriv, line_zero] using h

private theorem form_sub_rule (j : Dir) {A B : Point → Form State}
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) :
    partialD j (fun x => A x - B x) p = partialD j A p - partialD j B p := by
  have h := ((along_line (F := A) hA j).hasDerivAt.sub (along_line (F := B) hB j).hasDerivAt).deriv
  simpa only [partialD, LocalEnergy.sliceDeriv, line_zero] using h

theorem production_reassembled (h : Regular f p) :
    f.production p + f.m' p • f.Q p = f.spacingForms p + f.regularForms p := by
  have hm : partialD .a f.m p = f.m' p := by
    have hc : HasDerivAt (fun b => f.cut (p (some 0) + b)) (deriv f.cut (p (some 0))) 0 := by
      simpa using h.cutoff.hasDerivAt.comp_of_eq (0:ℝ)
        ((hasDerivAt_id' (0:ℝ)).const_add (p (some 0))) (by simp)
    have hh := (hc.const_mul f.ν).deriv
    simpa only [partialD, LocalEnergy.sliceDeriv, Fields.m, Fields.m',
      line, vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cartesian.e,
      Pi.single_eq_same, mul_one] using hh
  have hT := scalar_form_rule (p := p) .t h.spacing h.mass
  have hA := scalar_form_rule (p := p) .a (h.spacing.mul h.drift) h.mass
  have hY (i : Fin 2) := scalar_form_rule (p := p) (.y i) h.spacing (h.AD i)
  have hmQ : DifferentiableAt ℝ (fun y => f.m y • f.Q y) p :=
    h.m.smul (f := f.Q) h.Q
  have hBm : DifferentiableAt ℝ (fun y => f.B y - f.m y • f.Q y) p :=
    DifferentiableAt.sub (𝕜 := ℝ) (E := Point) (F := Form State)
      (f := f.B) (g := fun y => f.m y • f.Q y) (x := p) h.B hmQ
  have hJm : DifferentiableAt ℝ (fun y => (f.J y*f.σ y) • f.mass y) p :=
    (h.spacing.mul h.drift).smul (f := f.mass) h.mass
  have hN := form_add_rule (p := p) .a hJm hBm
  have hD := form_sub_rule (p := p) .a (show DifferentiableAt ℝ f.B p from h.B) hmQ
  have hQ := scalar_form_rule (p := p) .a (show DifferentiableAt ℝ f.m p from h.m)
    (show DifferentiableAt ℝ f.Q p from h.Q)
  have hj := scalar_product_rule (p := p) .a h.spacing h.drift
  change partialD .t (fun x => f.J x • f.mass x) p +
    partialD .a (fun x => (f.J x * f.σ x) • f.mass x + (f.B x - f.m x • f.Q x)) p +
    (∑ i : Fin 2, partialD (.y i) (fun x => f.J x • f.AD i x) p) +
    f.m' p • f.Q p = _
  rw [hT,hN,hA,hD,hQ,hm,hj, mul_comm (partialD .a f.J p) (f.σ p)]
  simp_rw [hY]
  simp only [Fields.spacingForms,Fields.driftJ,Fields.regularForms,Fin.sum_univ_two,
    add_smul,smul_add,mul_smul]
  ext z w
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end Regular

namespace Graph

variable {G : Graph} {W : Point → Col} {p : Point} {e : Errors}

theorem compression_reassembled (hj : G.spacingEquation p) :
    G.compression p =
      G.fields.driftJ p - (∑ i, G.d i p * partialD (.y i) G.fields.J p) +
        G.fields.J p * (partialD .a G.fields.σ p - ∑ i, partialD (.y i) (G.d i) p) := by
  have hh := G.normal_compression hj
  unfold Graph.compression
  rw [hh]
  ring

/-- The coefficient contribution with all explicit spacing hits removed. -/
def lowerRegularCoefficient (G : Graph) (W : Point → Col) (p : Point) : ℝ :=
  G.fields.regularForms p (G.Z W p) (G.Z W p) +
    G.fields.J p * (partialD .a G.fields.σ p - ∑ i, partialD (.y i) (G.d i) p) *
      G.squareY W p

end Graph

end MHDFourCusp.MHD.PressureEnergy

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureEnergy (Graph Col partialD totalDiv)
open PressureRows (Chart Axis D db dy)
open Divergence (dt)
open scoped ContDiff Topology

variable {G : Graph} {W : Point → Col} {p : Point}

def lowerNativeSpacing (G : Graph) (W : Point → Col) (p : Point) : ℝ :=
  G.fields.driftJ p * lowerSpacingMass G W p +
    ∑ i : Axis, partialD (.y i) G.fields.J p * lowerSpacingSide G W p i

/-- Column work is written before projecting the actual commuted
sources. The identity does not require zero compatibility curls. -/
def lowerRemaining (G : Graph) (W : Point → Col) (p : Point) : ℝ :=
  2 * G.fields.A p (G.fields.test p (G.Z W p)) (G.fields.JL (G.Z W) p) +
    TransportFlux.paired (G.c p) (W p) (G.fields.A p)
      (TransportFlux.material (G.c p) (G.curve W p)) +
    G.fields.cross (G.Z W) p + G.errorY W p + G.lowerRegularCoefficient W p

theorem lower_native_balance_reassembled (h : G.Smooth W p)
    (hj : G.spacingEquation p) :
    ColumnFlux.divergence (G.flux W p) + G.fields.m' p * G.squareM W p =
      lowerNativeSpacing G W p + lowerRemaining G W p := by
  have hProd₀ := congrArg (fun M => M (G.Z W p) (G.Z W p))
    h.regular.production_reassembled
  have hProd : G.fields.production p (G.Z W p) (G.Z W p) +
      G.fields.m' p * G.squareM W p =
      G.fields.spacingForms p (G.Z W p) (G.Z W p) +
        G.fields.regularForms p (G.Z W p) (G.Z W p) := by
    simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      G.fields.square h.regular.state,Graph.squareM] using hProd₀
  have hY : ColumnFlux.divergence (G.Yflux W p) =
      G.compression p * G.squareY W p + G.errorY W p +
        TransportFlux.paired (G.c p) (W p) (G.fields.A p)
          (TransportFlux.material (G.c p) (G.curve W p)) := by
    have hY' := TransportFlux.identity h.realizes h.transport_frame
    rw [h.compression_eq hj] at hY'
    exact hY'
  rw [h.flux_divergence, h.regular.local_energy h.Z, hY, G.compression_reassembled hj]
  unfold lowerNativeSpacing lowerRemaining Graph.lowerRegularCoefficient
    lowerSpacingMass lowerSpacingSide
  simp only [PressureEnergy.Fields.spacingForms,Fin.sum_univ_two,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul] at hProd ⊢
  linarith only [hProd]

/-- The Piola identity on the actual lower current. The raw commuted
column work is retained separately; the spacing equation is
supplied by the chart itself. -/
theorem entrance_lower_balance_reassembled
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (hq : q.Valid (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    G.FrameC1 p → Graph.ColumnC1 W p →
    totalDiv (affineLowerCurrent G W t d₀ g) x +
      g x * (G.fields.m' p * G.squareM W p) =
      g x * lowerNativeSpacing G W p + g x * lowerRemaining G W p := by
  intro p G W hG hW
  have hn := lower_native_balance_reassembled (hG.smooth hW) (PressureEnergy.Solution.spacing hq cut ν)
  have hd := actual_entrance_clock_divergence t db d₀ g x (G.current W .t)
    (G.current W .a) (fun i => G.current W (.y i)) ht hb hy hg h0 hgb
    ((hG.current hW .t).differentiableAt le_rfl)
    ((hG.current hW .a).differentiableAt le_rfl)
    (fun i => ((hG.current hW (.y i)).differentiableAt le_rfl))
  have hdiv : totalDiv (affineLowerCurrent G W t d₀ g) x =
      g x * totalDiv (G.current W) p := by
    simpa only [totalDiv,PressureEnergy.spaceDiv,PressureEnergy.diagonal,
      PressureEnergy.vec,dt,db,dy,Divergence.dx,D,affineLowerCurrent,add_assoc] using hd
  rw [hdiv,hG.divergence hW,← mul_add,hn,mul_add]

theorem lower_native_spacing_on_actual_clock
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word)
    (h : Smooth q (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    lowerNativeSpacing G W p =
      (D dt q.J p + G.fields.σ p * D db q.J p) * lowerSpacingMass G W p +
      ∑ i, D (dy i) q.J p * lowerSpacingSide G W p i := by
  intro p G W
  have hJ : DifferentiableAt ℝ q.J p := h.packed.snd.fst.fst.differentiableAt (by simp)
  have hPart (j : PressureEnergy.Dir) : partialD j G.fields.J p =
      D (PressureEnergy.vec j) q.J p :=
    PressureEnergy.partial_eq hJ j
  simp only [lowerNativeSpacing,PressureEnergy.Fields.driftJ,hPart] <;> rfl

/-- Retain both the normal-multiplier square and the signed compression.
The latter is not discarded when estimating the remaining terms. -/
theorem entrance_lower_signed_balance
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (h : Smooth q (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let J := q.J ∘ F
    let a := fun i : Axis => t x * D (dy i) g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    G.FrameC1 p → Graph.ColumnC1 W p →
    totalDiv (affineLowerCurrent G W t d₀ g) x +
      g x * (G.fields.m' p * G.squareM W p) - D dt J x * lowerTiltedMass G W p a =
      g x * (G.fields.σ p * D db J x * lowerSpacingMass G W p +
        ∑ i, D (dy i) J x * lowerSpacingSide G W p i) + g x * lowerRemaining G W p := by
  intro F p J a G W hG hW
  rw [entrance_lower_balance_reassembled q t d₀ g cut ν x α ht hb hy hg h0 hgb h.valid hG hW,
    lower_native_spacing_on_actual_clock q t d₀ g cut ν x α h,
    entrance_lower_spacing_from_current q t d₀ g cut ν x α ht hb hy
      (hg.differentiableAt (by decide)) h0.self_of_nhds hgb h]
  abel

end MHDFourCusp.MHD.PressureWord.Top

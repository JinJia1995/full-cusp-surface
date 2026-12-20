import Geometric

/-!
# Pointwise geometric energy estimates in Sections 5 and 9

In a column H = J X − b R, only X can contain an unweighted state
derivative. We keep the factor J in front of X until after pairing
with H. The estimates below use no lower bound on J.
-/

namespace Cusp.GeoBounds

noncomputable section
open Cusp.Column Cusp.Column.Dir Cusp.Geometric

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

/-- g and U bound the geometric and state components separately. -/
structure Size (u : Data ι E) (g U : ℝ) : Prop where
  hj : |u.j| ≤ g
  hk : ∀ i, |u.k i| ≤ g
  hv : ‖u.v‖ ≤ U
  hw : ∀ i, ‖u.w i‖ ≤ U

/-- The pair (X,b) in the normal flux. The derivative dX acts on
coefficients only. -/
structure Piece (ι E : Type*) where
  X : E
  b : ℝ
  dX : Dir ι → E

variable (c : Coeff ι E) (δ : Dir ι → Variation ι E)

def Piece.H (z : Piece ι E) := Flux.geometric c.R z.X c.J z.b

def Piece.T (z : Piece ι E) (ν : Dir ι) :=
  c.J • z.dX ν + (δ ν).J • z.X - z.b • (δ ν).R

def slope (u : Data ι E) (i : ι) : Piece ι E :=
  ⟨c.Y u i, u.k i, fun ν => -(u.k i • (δ ν).V)⟩

theorem slope_T (u : Data ι E) (i : ι) (ν : Dir ι) :
    (slope c δ u i).T c δ ν = coeffGi c u (δ ν) i := by
  simp only [Piece.T, slope, coeffGi, smul_neg]
  abel

variable [Fintype ι]

def spacing (u : Data ι E) : Piece ι E :=
  ⟨Xa c u, u.j, fun ν => coeffXa u (δ ν)⟩

/-- Uniform bounds for the primitive coefficients on the fixed neighborhood.
The sums can absorb the finite transverse dimension. -/
structure Bounds (K : ℝ) : Prop where
  nonneg : 0 ≤ c.J
  J : c.J ≤ K
  R : ‖c.R‖ ≤ K
  V : ‖c.V‖ ≤ K
  Ri : (∑ i, ‖c.Ri i‖) ≤ K
  dJ : ∀ ν, |(δ ν).J| ≤ K
  dR : ∀ ν, ‖(δ ν).R‖ ≤ K
  dV : ∀ ν, ‖(δ ν).V‖ ≤ K
  dRi : ∀ ν, (∑ i, ‖(δ ν).Ri i‖) ≤ K
  one : 1 ≤ K

structure Control (z : Piece ι E) (K g U : ℝ) : Prop where
  hg : 0 ≤ g
  hu : 0 ≤ U
  hb : |z.b| ≤ g
  hX : ‖z.X‖ ≤ K * (g + U)
  hd : ∀ ν, ‖z.dX ν‖ ≤ K * (g + U)

variable {c δ} {K g U : ℝ} {u : Data ι E} {z : Piece ι E}

theorem sum_bound (v : ι → E) (s : Size u g U) (h : (∑ i, ‖v i‖) ≤ K) :
    ‖∑ i, u.k i • v i‖ ≤ g * K := by
  calc
    _ ≤ ∑ i, ‖u.k i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, g * ‖v i‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (s.hk i) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h ((abs_nonneg _).trans s.hj)

theorem spacing_control (h : Bounds c δ K) (s : Size u g U) :
    Control (spacing c δ u) K g U := by
  have hg := (abs_nonneg _).trans s.hj
  have hu := (norm_nonneg _).trans s.hv
  have aux (r : ℝ) (v : ι → E) (hr : |r| ≤ K) (hv : (∑ i, ‖v i‖) ≤ K) :
      ‖r • u.v + ∑ i, u.k i • v i‖ ≤ K * (g + U) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, mul_add, add_comm (K * g), mul_comm K g]
    exact add_le_add (mul_le_mul hr s.hv (norm_nonneg _) (h.nonneg.trans h.J)) (sum_bound _ s hv)
  exact ⟨hg, hu, s.hj, aux c.J c.Ri (by rw [abs_of_nonneg h.nonneg]; exact h.J) h.Ri,
    fun ν => aux (δ ν).J (δ ν).Ri (h.dJ ν) (h.dRi ν)⟩

theorem slope_control (h : Bounds c δ K) (s : Size u g U) (i : ι) :
    Control (slope c δ u i) K g U := by
  have hg := (abs_nonneg _).trans s.hj
  have hu := (norm_nonneg _).trans s.hv
  have aux (v : E) (hv : ‖v‖ ≤ K) : ‖u.k i • v‖ ≤ K * g := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul hv (s.hk i) (abs_nonneg _) (h.nonneg.trans h.J)
  refine ⟨hg, hu, s.hk i, ?_, fun ν => ?_⟩
  · change ‖u.w i - u.k i • c.V‖ ≤ _
    rw [mul_add, add_comm (K * g)]
    exact (norm_sub_le _ _).trans (add_le_add
      ((s.hw i).trans (le_mul_of_one_le_left hu h.one)) (aux _ h.V))
  · change ‖-(u.k i • (δ ν).V)‖ ≤ _
    rw [norm_neg]
    exact (aux _ (h.dV ν)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hu) (h.nonneg.trans h.J))

/-- The extra state factor in H has weight J. -/
theorem H_bound (h : Bounds c δ K) (p : Control z K g U) :
    ‖z.H c‖ ≤ K * (g + c.J * (g + U)) := by
  unfold Piece.H Flux.geometric
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h.nonneg]
  calc
    _ ≤ c.J * (K * (g + U)) + g * K := add_le_add
      (mul_le_mul_of_nonneg_left p.hX h.nonneg) (mul_le_mul p.hb h.R (norm_nonneg _) p.hg)
    _ = _ := by ring

/-- The derivative of the prefactor costs |Jν|, which must be retained
in the normal direction. -/
theorem T_bound (h : Bounds c δ K) (p : Control z K g U) (ν : Dir ι) :
    ‖z.T c δ ν‖ ≤ K * (g + (c.J + |(δ ν).J|) * (g + U)) := by
  unfold Piece.T
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
  calc
    _ ≤ c.J * (K * (g + U)) + |(δ ν).J| * (K * (g + U)) + g * K := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.nonneg]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (p.hd ν) h.nonneg)
        (mul_le_mul_of_nonneg_left p.hX (abs_nonneg _)))
        (mul_le_mul p.hb (h.dR ν) (norm_nonneg _) p.hg)
    _ = _ := by ring

def weight (J q g U : ℝ) := g * (g + U) + (J + q) * (g + U)^2

theorem weight_le {J q : ℝ} (hJ : 0 ≤ J) (hq : 0 ≤ q) (hJK : J ≤ K) (hqK : q ≤ K)
    (hg : 0 ≤ g) (hu : 0 ≤ U) :
    weight J q g U ≤ (1 + 4*K) * ((J + q)*U^2 + g*U + g^2) := by
  have hk := hJ.trans hJK
  have hqj : J + q ≤ 2 * K := by linarith only [hJK, hqK]
  unfold weight
  linarith only [mul_le_mul_of_nonneg_right hqj (show 0 ≤ g^2 + 2*g*U by positivity),
    show 0 ≤ K * g^2 by positivity, show 0 ≤ K * ((J + q)*U^2) by positivity]

/-- The dual norm estimate is used with several different energy matrices. -/
theorem pair_le (A : Form E) (v w : E) :
    |A v w| ≤ ‖A‖ * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  exact ((A v).le_opNorm w).trans (mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg _))

/-! ## Differentiating the coefficients

A stands respectively for the density, the drift form, or a transverse
form. S is the symmetric normal form (v,w) ↦ B(v,Mw). The normal
contribution is differentiated after reducing the flux to J S(X,X).
-/

def quadratic (A dA : Form E) (H T : E) := dA H H + A T H + A H T

def normal (S dS : Form E) (X dX : E) (J j : ℝ) :=
  j * S X X + J * quadratic S dS X dX

theorem quadratic_deriv {A : ℝ → Form E} {H : ℝ → E} {s : ℝ} {dA : Form E} {T : E}
    (hA : HasDerivAt A dA s) (hH : HasDerivAt H T s) :
    HasDerivAt (fun r => A r (H r) (H r)) (quadratic (A s) dA (H s) T) s := by
  simpa only [quadratic, ContinuousLinearMap.add_apply] using
    (hA.clm_apply hH).clm_apply hH

theorem normal_derivative {S : ℝ → Form E} {X : ℝ → E} {J : ℝ → ℝ}
    {s j : ℝ} {dS : Form E} {dX : E}
    (hS : HasDerivAt S dS s) (hX : HasDerivAt X dX s) (hJ : HasDerivAt J j s) :
    HasDerivAt (fun r => J r * S r (X r) (X r))
      (normal (S s) dS (X s) dX (J s) j) s :=
  hJ.mul (quadratic_deriv hS hX)

theorem quadratic_le (A dA : Form E) (H T : E) {D : ℝ} (hH : ‖H‖ ≤ D) (hT : ‖T‖ ≤ D) :
    |quadratic A dA H T| ≤ (‖dA‖ + 2*‖A‖) * D * ‖H‖ := by
  unfold quadratic
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right hH (show 0 ≤ ‖dA‖ * ‖H‖ by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hT (show 0 ≤ ‖A‖ * ‖H‖ by positivity)
  linarith only [h₁, h₂, pair_le dA H H, pair_le A H T, pair_le A T H]

def factor (K : ℝ) := K * (1 + 2*K)

theorem coarse (h : Bounds c δ K) (p : Control z K g U) (ν : Dir ι) :
    ‖z.H c‖ ≤ factor K * (g + U) ∧ ‖z.T c δ ν‖ ≤ factor K * (g + U) := by
  have hk := h.nonneg.trans h.J
  have hg := p.hg
  have hu := p.hu
  have hl : g ≤ g + U := le_add_of_nonneg_right hu
  have ha : 0 ≤ g + U := by positivity
  have h₁ : c.J + |(δ ν).J| ≤ 2*K := by linarith only [h.J, h.dJ ν]
  have h₂ : c.J ≤ 2*K := by linarith only [h.J, hk]
  unfold factor
  rw [mul_assoc K, add_mul, one_mul]
  exact ⟨(H_bound h p).trans (mul_le_mul_of_nonneg_left
    (add_le_add hl (mul_le_mul_of_nonneg_right h₂ ha)) hk),
    (T_bound h p ν).trans (mul_le_mul_of_nonneg_left
    (add_le_add hl (mul_le_mul_of_nonneg_right h₁ ha)) hk)⟩

theorem regular_le (h : Bounds c δ K) (p : Control z K g U) (ν : Dir ι) (A dA : Form E) :
    |quadratic A dA (z.H c) (z.T c δ ν)| ≤
      ((‖dA‖ + 2*‖A‖) * factor K * K) * weight c.J |(δ a).J| g U := by
  have hk := h.nonneg.trans h.J
  have hg := p.hg
  have hu := p.hu
  have hf : 0 ≤ factor K := by unfold factor; positivity
  obtain ⟨hH, hT⟩ := coarse h p ν
  refine (quadratic_le _ _ _ _ hH hT).trans ?_
  calc
    _ ≤ (‖dA‖ + 2*‖A‖) * (factor K * (g + U)) * (K * (g + c.J * (g + U))) :=
      mul_le_mul_of_nonneg_left (H_bound h p) (by positivity)
    _ = ((‖dA‖ + 2*‖A‖) * factor K * K) * weight c.J 0 g U := by unfold weight; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold weight
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (add_le_add (le_refl _) (abs_nonneg _)) (sq_nonneg _))

theorem normal_le (h : Bounds c δ K) (p : Control z K g U) (S dS : Form E) :
    |normal S dS z.X (z.dX a) c.J (δ a).J| ≤
      ((‖dS‖ + 3*‖S‖) * K^2) * weight c.J |(δ a).J| g U := by
  have hj := h.nonneg
  have hk := hj.trans h.J
  have hg := p.hg
  have hu := p.hu
  let D := K * (g + U)
  have hd : 0 ≤ D := by unfold D; positivity
  have hx : |S z.X z.X| ≤ ‖S‖ * D * D := (pair_le S _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left p.hX (norm_nonneg S)) p.hX
      (norm_nonneg _) (by positivity))
  have hq : |quadratic S dS z.X (z.dX a)| ≤ (‖dS‖ + 2*‖S‖) * D * D :=
    (quadratic_le _ _ _ _ p.hX (p.hd a)).trans
      (mul_le_mul_of_nonneg_left p.hX (by positivity))
  unfold normal
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul c.J, abs_of_nonneg hj]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hq hj)).trans ?_
  have hf : 0 ≤ (‖dS‖ + 3*‖S‖) * K^2 * (g*(g+U)) := by positivity
  have h₁ : 0 ≤ (‖dS‖ + 2*‖S‖) * |(δ a).J| * D^2 := by positivity
  have h₂ : 0 ≤ ‖S‖ * c.J * D^2 := by positivity
  unfold weight
  dsimp only [D] at *
  linarith only [hf, h₁, h₂]

/-! ## Testing the actual equations

Dividing the unpaired vector equation by J would reintroduce the singular
coefficient. In the energy identity the adjoint relation removes it first.
-/

def tangent (c : Coeff ι E) (T : Dir ι → E) :=
  c.along T + ∑ i, c.D i (T (y i))

def paired (B : Form E) (c : Coeff ι E) (δ : Dir ι → Variation ι E)
    (z : Piece ι E) (source : E) :=
  B (z.H c) (source + tangent c (z.T c δ)) + B z.X (c.M (z.T c δ a))

theorem pair_cancel (B : Form E) (hM : ∀ v w, B (c.M v) w = B v (c.M w))
    (hR : c.M c.R = 0) (f : Dir ι → E) (source : E)
    (he : c.JL f = c.J • source + c.JL (z.T c δ)) :
    B (z.H c) (c.JL f) = c.J * paired B c δ z source := by
  have hz : B (z.H c) (c.M (z.T c δ a)) = c.J * B z.X (c.M (z.T c δ a)) := by
    rw [← hM, Piece.H, Flux.geometric, map_sub, map_smul, map_smul, hR, smul_zero,
      sub_zero, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hM]
  rw [he, Coeff.JL, map_add, map_add, hz, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold paired tangent
  simp only [map_add]
  ring

theorem actual_pair {x : Dir ι → Data ι E} {e : Errors ι E}
    (h : Raw c x e) (hR : c.M c.R = 0) (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (B : Form E) (hM : ∀ v w, B (c.M v) w = B v (c.M w))
    (b : Dir ι → Curve ι E) (hb : ∀ ν, Realizes (b ν) c u (x ν) (δ ν)) :
    B (Gₐ c u) (c.JL (fun ν => deriv (fun r => Gₐ ((b ν).coeff r) ((b ν).data r)) 0)) =
      c.J * paired B c δ (spacing c δ u)
        (c.J • e.v - e.j • c.R + c.J • (∑ i, e.k i • c.Ri i)) ∧
    ∀ i, B (Gᵢ c u i)
      (c.JL (fun ν => deriv (fun r => Gᵢ ((b ν).coeff r) ((b ν).data r) i) 0)) =
      c.J * paired B c δ (slope c δ u i)
        (c.J • e.w i - e.k i • (c.R + c.J • c.V) + c.M (e.compat i)) := by
  obtain ⟨ha, hi⟩ := Geometric.actual h hR hRi u δ b hb
  constructor
  · exact pair_cancel (z := spacing c δ u) B hM hR _ _ ha
  · intro i
    apply pair_cancel (z := slope c δ u i) B hM hR
    simpa only [show (slope c δ u i).T c δ = (fun ν => coeffGi c u (δ ν) i)
      from funext (slope_T c δ u i)] using hi i

/-- A direct bound on the coefficient term from the normal matrix
in the actual equations. The common J has already canceled in pair_cancel. -/
theorem actual_normal_le (h : Bounds c δ K) (p : Control z K g U) (B : Form E) :
    |B z.X (c.M (z.T c δ a))| ≤
      (‖B‖ * ‖c.M‖ * K^2) * weight c.J |(δ a).J| g U := by
  have hk := h.nonneg.trans h.J
  have hg := p.hg
  have hu := p.hu
  have hm := (c.M.le_opNorm (z.T c δ a)).trans
    (mul_le_mul_of_nonneg_left (T_bound h p a) (norm_nonneg c.M))
  refine (pair_le B _ _).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left p.hX (norm_nonneg B)) hm
      (norm_nonneg _) (by positivity)).trans ?_)
  unfold weight
  exact le_of_eq (by ring)

def driftSize (c : Coeff ι E) := 1 + |c.σ| + ∑ i, ‖c.D i‖

theorem tangent_le (h : Bounds c δ K) (p : Control z K g U) :
    ‖tangent c (z.T c δ)‖ ≤ driftSize c * (factor K * (g + U)) := by
  let L := factor K * (g + U)
  have hs (ν : Dir ι) : ‖z.T c δ ν‖ ≤ L := (coarse h p ν).2
  have hb : ‖c.σ • z.T c δ a‖ ≤ |c.σ| * L := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hs a) (abs_nonneg _)
  unfold tangent Coeff.along driftSize
  rw [add_mul, one_add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hs t) hb)) ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    ((c.D i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hs (y i)) (norm_nonneg (c.D i))))

/-- After testing, the coefficient error in the actual equation has
the same weight as the differentiated energy flux. -/
theorem actual_error_le (h : Bounds c δ K) (p : Control z K g U) (B : Form E) (src : E) :
    |paired B c δ z src - B (z.H c) src| ≤
    (‖B‖ * driftSize c * factor K * K + ‖B‖ * ‖c.M‖ * K^2) *
      weight c.J |(δ a).J| g U := by
  have hk := h.nonneg.trans h.J
  have hg := p.hg
  have hu := p.hu
  have hd : 0 ≤ driftSize c := by unfold driftSize; positivity
  have hf : 0 ≤ factor K := by unfold factor; positivity
  rw [paired, map_add, add_assoc, add_sub_cancel_left, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (actual_normal_le h p B))
  refine (pair_le _ _ _).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (H_bound h p) (norm_nonneg B)) (tangent_le h p)
      (norm_nonneg _) (by have := h.nonneg; positivity)).trans ?_)
  calc
    _ = (‖B‖ * driftSize c * factor K * K) * weight c.J 0 g U := by unfold weight; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold weight
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (add_le_add (le_refl _) (abs_nonneg _)) (sq_nonneg _))

/-! ## The complete coefficient contribution

Use Aₜ = B, Aₐ = σ B and Aᵢ(v,w) = B(v,Dᵢw). The estimate is valid
for arbitrary continuous forms and the independently specified derivatives
of those forms. This also allows coefficients of the energy matrix to vary.
-/

structure Forms (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : Dir ι → Form E
  dA : Dir ι → Form E
  S : Form E
  dS : Form E

def remainder (f : Forms ι E) (c : Coeff ι E) (δ : Dir ι → Variation ι E) (z : Piece ι E) :=
  let r := fun ν => quadratic (f.A ν) (f.dA ν) (z.H c) (z.T c δ ν)
  r t + r a + (∑ i, r (y i)) + normal f.S f.dS z.X (z.dX a) c.J (δ a).J

def cost (f : Forms ι E) (K : ℝ) :=
  let l := fun ν => (‖f.dA ν‖ + 2*‖f.A ν‖) * factor K * K
  l t + l a + (∑ i, l (y i)) + (‖f.dS‖ + 3*‖f.S‖) * K^2

theorem remainder_le (f : Forms ι E) (h : Bounds c δ K) (p : Control z K g U) :
    |remainder f c δ z| ≤ cost f K * weight c.J |(δ a).J| g U := by
  have hr (ν : Dir ι) := regular_le h p ν (f.A ν) (f.dA ν)
  unfold remainder cost
  dsimp only
  rw [add_mul, add_mul, add_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (normal_le h p _ _))
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_add_le _ _).trans (add_le_add (hr t) (hr a))
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hr (y i))

/-- The pointwise bound (geocoeff) summed over the spacing and all slopes.
Its constant uses the finite dimension and the norms of the coefficients
and their first derivatives. It is independent of the minimum spacing. -/
theorem geocoeff (f : Forms ι E) (h : Bounds c δ K) (s : Size u g U) :
    |remainder f c δ (spacing c δ u)| + (∑ i, |remainder f c δ (slope c δ u i)|) ≤
    ((1 + (Fintype.card ι : ℝ)) * cost f K * (1 + 4*K)) *
      ((c.J + |(δ a).J|)*U^2 + g*U + g^2) := by
  have hp := spacing_control h s
  have hx := add_le_add (remainder_le f h hp)
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => remainder_le f h (slope_control h s i))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hx
  have hk := h.nonneg.trans h.J
  have hc : 0 ≤ cost f K := by
    unfold cost factor
    dsimp only
    positivity
  refine hx.trans ?_
  rw [← one_add_mul, ← mul_assoc, mul_assoc ((1 + (Fintype.card ι : ℝ)) * cost f K)]
  exact mul_le_mul_of_nonneg_left
    (weight_le h.nonneg (abs_nonneg _) h.J (h.dJ a) hp.hg hp.hu) (by positivity)

/-- The loss in the geometric coefficient bound is at most μ⁻¹ᐟ²
when |Jₐ| ≤ C √J. This estimate also covers zero data. -/
theorem close_weight {J q μ C : ℝ} (hμ : 0 < μ) (hm : μ ≤ J) (hc : 0 ≤ C)
    (hq : q ≤ C * Real.sqrt J) (g U : ℝ) :
    (J + q)*U^2 + g*U + g^2 ≤
      (1 + (C + 1/2)/Real.sqrt μ) * (g^2 + J*U^2) := by
  have hj := hμ.le.trans hm
  have hr := Real.sqrt_pos.mpr hμ
  have hq' : q * Real.sqrt μ ≤ C * J := by
    calc
      _ ≤ C * Real.sqrt J * Real.sqrt μ := mul_le_mul_of_nonneg_right hq hr.le
      _ ≤ C * Real.sqrt J * Real.sqrt J :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity)
      _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hj]
  have hy := sq_nonneg (g - Real.sqrt μ * U)
  rw [sub_sq, mul_pow, Real.sq_sqrt hμ.le] at hy
  apply le_of_mul_le_mul_right _ hr
  rw [mul_right_comm (1 + (C + 1/2)/Real.sqrt μ), add_mul (1:ℝ) ((C + 1/2)/Real.sqrt μ),
    div_mul_cancel₀ _ hr.ne']
  linarith only [mul_le_mul_of_nonneg_right hq' (sq_nonneg U), hy,
    mul_le_mul_of_nonneg_right hm (sq_nonneg U), mul_nonneg hc (sq_nonneg g)]

end
end Cusp.GeoBounds

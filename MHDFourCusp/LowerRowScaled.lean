import MHDFourCusp.LowerRowUniform
import MHDFourCusp.SmallDensity

/-!
# A compact lower-row coefficient test in normalized pressure units

The row norm itself is not needed in LowerRows.Bounds. The projection,
normal and transverse matrices, and drift are invariant after
normalizing the residuals. V and the right polarization acquire a
factor ε, which only helps the upper bounds.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerRows
open Cusp StripNorm LocalOperator
open PressureRows (Chart Eigen)
open PressureEnergy (Dir partialD)
open LowerMatrix (normalized normalized_smooth)
open SmallFrozen (scaleCoeff)
open scoped ContDiff

variable {q : Chart} {e : Eigen} {x : Point} {K : Set Q} {D L ε : ℝ}

private theorem normalized_partial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Smooth q x) {A : Q → F} (ha : ContDiffAt ℝ ∞ A (normalized ε (state q x)))
    (hd : ∀ i, ‖gradient (normalized ε ∘ state q) x i‖ ≤ D)
    (hA : ‖fderiv ℝ A (normalized ε (state q x))‖ * D ≤ L) (j : Dir) :
    ‖partialD j (A ∘ normalized ε ∘ state q) x‖ ≤ L := by
  have hy := ((normalized_smooth ε).contDiffAt.comp x h.packed).differentiableAt (by simp)
  have ha' := ha.differentiableAt (by simp)
  rw [PressureEnergy.partial_eq (ha'.comp x hy), fderiv_comp x ha' hy,
    ContinuousLinearMap.comp_apply, vec_eq]
  exact ((fderiv ℝ A (normalized ε (state q x))).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _)).trans hA)

private theorem projection_fixed (he : ε ≠ 0) {c : SmallFrozen.Coeff} :
    (scaleCoeff ε c).P = c.P := by
  apply ContinuousLinearMap.ext
  intro v
  change v - (ε⁻¹ * c.ℓ v) • (ε • c.R) = v - c.ℓ v • c.R
  rw [smul_smul, mul_right_comm, inv_mul_cancel₀ he, one_mul]

private theorem operator_fixed (g : FirstRange (symbols e) K D L)
    (he : 0 < ε) (hu : ε ≤ 1) (heq : q.e = e.scaled ε) (h : Smooth q x)
    (hk : normalized ε (state q x) ∈ K)
    (hd : ∀ i, ‖gradient (normalized ε ∘ state q) x i‖ ≤ D) :
    LocalOperator.Bounds (Top.c q x) ((Top.base q).change x) L := by
  let f := normalized ε ∘ state q
  let c := (symbols e).coeff (f x)
  have hv := g.bounds _ hk
  have hs := (g.regular _ hk).smooth
  have hce : Top.c q x = scaleCoeff ε c := SmallDensity.chart_coeff he.ne' heq (g.regular _ hk)
  have hv₀ {a : State} (ha : ‖a‖ ≤ L) : ‖ε • a‖ ≤ L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ha
  have hM : (Top.base q).fields.M = (fun z => ((symbols e).coeff z).M) ∘ f := by
    funext y
    change ((symbols q.e).coeff (state q y)).M = _
    rw [heq]
    rfl
  have hC (i : Fin 2) : (Top.base q).C i = (fun z => ((symbols e).coeff z).C i) ∘ f := by
    funext y
    change ((symbols q.e).coeff (state q y)).C i = _
    rw [heq]
    rfl
  have hV : (Top.base q).V = fun y => ε • ((symbols e).coeff (f y)).V := by
    funext y
    change (state q y).2.2.1 = ε • (ε⁻¹ • (state q y).2.2.1)
    rw [smul_inv_smul₀ he.ne']
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hce]; exact hv.normal
  · rw [hce]; exact hv.speed
  · rw [hce]; exact hv₀ hv.slope
  · rw [hce]; exact hv₀ hv.polar
  · intro i
    rw [hce]
    exact hv.shift i
  · intro i
    rw [hce]
    exact hv.transverse i
  · intro j
    change ‖partialD j (Top.base q).fields.M x‖ ≤ L
    rw [hM]
    exact normalized_partial h hs.M hd hv.dM j
  · intro j i
    change ‖partialD j ((Top.base q).C i) x‖ ≤ L
    rw [hC]
    exact normalized_partial h (hs.transverse i) hd (hv.dC i) j
  · intro j
    change ‖partialD j (Top.base q).V x‖ ≤ L
    let A := (fun z => ((symbols e).coeff z).V) ∘ f
    have hA : DifferentiableAt ℝ A x := (hs.V.comp x
      ((normalized_smooth ε).contDiffAt.comp x h.packed)).differentiableAt (by simp)
    rw [hV]
    change ‖partialD j (fun y => ε • A y) x‖ ≤ L
    rw [PressureEnergy.partial_eq (hA.const_smul ε), (hA.hasFDerivAt.const_smul ε).fderiv,
      ContinuousLinearMap.smul_apply, ← PressureEnergy.partial_eq hA]
    exact hv₀ (normalized_partial h hs.V hd hv.dV j)

/-- One L₂ controls the lower rows on every actual prefix in the same
normalized compact range, independently of the small amplitude. -/
theorem uniform_scaled (hc : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hs : ∀ z ∈ K, ContDiffAt ℝ ∞ Top.form z) (D : ℝ) :
    ∃ L ≥ (1:ℝ), ∀ {ε : ℝ} {q : Chart} {x : Point},
      0 < ε → ε ≤ 1 → q.e = e.scaled ε → Smooth q x →
      normalized ε (state q x) ∈ K →
      (∀ i, ‖gradient (normalized ε ∘ state q) x i‖ ≤ D) → Bounds q x L := by
  obtain ⟨p,hp⟩ := FirstRange.entry hc D (fun z => ((symbols e).coeff z).P)
    (fun z hz => (hr z hz).smooth.proj)
  obtain ⟨s,hσ⟩ := FirstRange.entry hc D (fun z => ((symbols e).coeff z).σ)
    (fun z hz => (hr z hz).smooth.σ)
  obtain ⟨d,hd⟩ := FirstRange.array hc D (fun i z => ((symbols e).coeff z).d i)
    (fun i z hz => (hr z hz).smooth.d i)
  obtain ⟨m,hf⟩ := FirstRange.entry hc D Top.form hs
  let j := m
  let R := j + s * j + ∑ _i : Fin 2, d * j
  obtain ⟨L,hL,hg⟩ := firstRange_exists hc hr D (max (max p d) (max m R))
  obtain ⟨hpd,hmR⟩ := max_le_iff.mp hL
  obtain ⟨hpL,hdL⟩ := max_le_iff.mp hpd
  obtain ⟨hmL,hRL⟩ := max_le_iff.mp hmR
  refine ⟨L,hg.one,?_⟩
  intro ε q x he hu heq h hk hD
  let z := normalized ε (state q x)
  let c := (symbols e).coeff z
  have he' : Top.c q x = scaleCoeff ε c := SmallDensity.chart_coeff he.ne' heq (hr _ hk)
  have hDr (i : Fin 2) : |(Top.c q x).d i| ≤ d := by
    rw [he', ← Real.norm_eq_abs]
    exact (hd i _ hk).1
  refine ⟨operator_fixed hg he hu heq h hk hD,hg.one,?_,fun i => (hDr i).trans hdL,?_,?_⟩
  · rw [he', projection_fixed he.ne']
    exact (hp _ hk).1.trans hpL
  · exact (hf _ hk).1.trans hmL
  have hSpeed : |(Top.c q x).σ| ≤ s := by
    rw [he', ← Real.norm_eq_abs]
    exact (hσ _ hk).1
  refine (lower_material (c := Top.c q x) (F := LocalEnergy.Form State) (r := j)
    (f := fun n => deriv ((Top.base q).S x n) 0) hSpeed hDr ?_).trans hRL
  intro n
  exact normalized_partial h (hs _ hk) hD (hf _ hk).2 n

end MHDFourCusp.MHD.PressureWord.LowerRows

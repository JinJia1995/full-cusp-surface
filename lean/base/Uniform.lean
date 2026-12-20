import Balances

/-!
# Uniform control from local bounds on two families of densities

The cutoff and the geometric squares are included in each density.
The full spatial norm is given by its squared density P. A nonnegative
collar allowance is sufficient, and its time derivative is not needed.
-/
namespace Cusp.Integrated
open Set MeasureTheory Spatial Spatial.Density Orders Absorption Balances
noncomputable section

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {a b t : ℝ} {ι κ : Type*}
  {m : Measure Z} [IsFiniteMeasure m]

/-- O is the pointwise collar term, for instance (1 - χ²)P.
The full norm is recovered after a single integration in space. -/
structure Comparison (m : Measure Z)
    (S : Finset ι) (T : Finset κ) (β : ι → ℝ) (γ : κ → ℝ)
    (f : ι → Density Z a b) (g : κ → Density Z a b) (t r K F ε : ℝ) where
  P : Z → ℝ
  O : Z → ℝ
  ip : Integrable P m
  io : Integrable O m
  norm : F^2 = ∫ z, P z ∂m
  collar : (∫ z, O z ∂m) ≤ ε^2
  bound : ∀ z, P z ≤ K * (Orders.combine S β r (fun i => (f i).val t) z +
    Orders.combine T γ r (fun i => (g i).val t) z + O z)

theorem compare {S : Finset ι} {T : Finset κ} {β : ι → ℝ} {γ : κ → ℝ}
    {f : ι → Density Z a b} {g : κ → Density Z a b}
    {K F ε : ℝ} {μ : ℝ → ℝ} (hK : 0 ≤ K)
    (h : Comparison m S T β γ f g t (μ t) K F ε) :
    F^2 ≤ K * (energy m S β μ f t + energy m T γ μ g t + ε^2) := by
  have hi := int_combine m S β (μ t) (fun i _ => int_val m (f i) t)
  have hj := int_combine m T γ (μ t) (fun i _ => int_val m (g i) t)
  have hm := integral_mono h.ip (((hi.add hj).add h.io).const_mul K) h.bound
  rw [integral_const_mul, integral_add' (hi.add hj) h.io, integral_add' hi hj,
    energy_identity m S β μ f, energy_identity m T γ μ g] at hm
  rw [h.norm]
  exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.collar) hK)

/-- The product of the two 3/10 losses gives 3/5. The remaining
coefficient ζ is added to the integrable error after absorbing the pairing. -/
theorem normalize {r ζ F B ε : ℝ} (hm : 0 < r) (h1 : r ≤ 1) (hζ : 0 < ζ) :
    B * (r ^ (-(9:ℝ)/10)*F^2 + ε^2) + ζ * (r ^ (-(3:ℝ)/5)*F^2) ≤
      (B+ζ) * (r ^ (-(9:ℝ)/10)*F^2 + ε^2) := by
  have h : r ^ (-(3:ℝ)/5)*F^2 ≤ r ^ (-(9:ℝ)/10)*F^2 :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hm h1 (by norm_num))
      (sq_nonneg F)
  rw [add_mul B ζ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (h.trans (le_add_of_nonneg_right (sq_nonneg ε))) hζ.le)

/-- Both high and lower energies are actual spatial integrals. The
pointwise estimates and the indicated bounds on the integrated remainders
must still be supplied by the commute-and-integrate argument for the PDE.
The auxiliary constants A₀ and G are fixed before ν and δ. -/
theorem uniform
    (S : Finset ι) (T : Finset κ) (p : ι → ℝ) (γ : κ → ℝ)
    (f : ι → Density Z a b) (g : κ → Density Z a b)
    (F μ : ℝ → ℝ) (J D : ℝ → Z → ℝ)
    {d : ℕ} {N L c c₀ cM D₀ M radius A₀ G ζ ν δ ε A B K C : ℝ}
    (param : Closure.Admissible c₀ cM D₀ M radius (cost A₀ G ζ) ζ ν δ)
    (hc₀ : 0 < c₀) (hab : a ≤ b) (hc : 0 < c) (hL : 0 ≤ L)
    (slab : Spacing.Slab J D μ a b)
    (hinit : μ a ≤ 1) (hpos : ∀ t ∈ Icc a b, ∀ z, 0 < J t z)
    (hfall : ∀ t ∈ Ico a b, ∀ z, D t z ≤ -c)
    (hratio : ∀ t ∈ Ico a b, ∀ z, -D t z ≤ (1+1/20)*c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hG : 0 < G)
    (hp : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ N) (hγ : ∀ i ∈ T, 0 ≤ γ i)
    (hN : 6/5 * Weights.s₀ d + L/(2*c) + 1 < 3/20 * N)
    (hf : ∀ t ∈ Icc a b, ∀ i ∈ S, ∀ z, 0 ≤ (f i).val t z)
    (hg : ∀ t ∈ Icc a b, ∀ i ∈ T, ∀ z, 0 ≤ (g i).val t z)
    (hstart : energy m S (fun i => Bootstrap.exponent d N (p i)) μ f a +
        energy m T γ μ g a ≤ C * ε^2)
    (cover : ∀ t ∈ Icc a b,
      Comparison m S T (fun i => Bootstrap.exponent d N (p i)) γ f g t (μ t) K (F t) ε)
    (H : ∀ t ∈ Ico a b, Upper m S (fun i => Bootstrap.exponent d N (p i)) p f
         (J t) (D t) t (μ t) L (A*((μ t) ^ (-(4:ℝ)/5)*F t ^ 2 + ε^2)))
    (Lw : ∀ t ∈ Ico a b, Lower m T γ g t (μ t) c₀ cM A₀ G ν δ D₀
         ((μ t) ^ (-(3:ℝ)/5)*F t ^ 2) (B*((μ t) ^ (-(9:ℝ)/10)*F t ^ 2 + ε^2))) :
    F b ^ 2 ≤ K * (Real.exp (10 * ((A+(B+ζ))*(K+1)) / c) * (C+1) * ε^2) := by
  let β (i : ι) := Bootstrap.exponent d N (p i)
  have hw := Spacing.clock slab hab hc hinit hpos hfall
  have hζ := param.zeta_pos
  refine Bootstrap.uniform S p (fun i => mass m (f i)) (energy m T γ μ g) F μ J D
    param hc₀ hab hc hL slab hinit hpos hfall hA (add_nonneg hB hζ.le) hK
    (fun i hi => (hp i hi).2) hN ?_ ?_ ?_ hstart ?_ ?_ ?_
  · intro t ht i hi
    exact integral_nonneg (hf t ht i hi)
  · intro t ht
    exact energy_pos m T γ μ g (hw.pos t ht) (hg t ht)
  · exact (energy_cont m S β μ f hw.cont hw.pos).add (energy_cont m T γ μ g hw.cont hw.pos)
  · intro t ht
    exact compare hK (cover t ht)
  · intro t ht q dq
    have hi := Ico_subset_Icc_self ht
    refine ⟨fun i => change m (f i) t, fun i _ => mass_right m (f i) ht, ?_⟩
    exact upper (H t ht) (hw.pos t hi) (fun z => (slab.least t hi).2 ⟨z,rfl⟩)
      hc (rate hw ht dq) (hratio t ht) (fun i hi => (hp i hi).1) hL
  · intro t ht
    have hi := Ico_subset_Icc_self ht
    obtain ⟨q,dq,hq⟩ := hw.falls t ht
    obtain ⟨l',dl,hl⟩ := low_derivative m T γ μ g ht (hw.pos t hi) dq
      (hq.trans (neg_nonpos.mpr hc.le)) hγ (hg t hi)
    have hs := hl.trans (lower (Lw t ht) hc₀ hζ hG)
    refine ⟨l',Real.sqrt (∫ z, (Lw t ht).x z ^ 2 ∂m),
      Real.sqrt (∫ z, (Lw t ht).y z ^ 2 ∂m),dl,?_⟩
    exact hs.trans (add_le_add le_rfl (normalize (hw.pos t hi)
      (Hierarchy.clock_le_one hw hi) hζ))

end
end Cusp.Integrated

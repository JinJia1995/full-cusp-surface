import FullCuspFamily

/-!
# Uniform construction of the individual first-contact problems

The clock size and the physical size are chosen in that order. The
untilted problem uses the original norm, without a clock error.
-/
namespace Cusp.FullClock
open Cartesian Set Strip StripNorm FullCurrent MeasureTheory Filter SimpleWave Branch
open scoped RealInnerProductSpace ContDiff Topology Real
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

def baseTime (w : ℝ → ℝ) (x₀ τ : ℝ) := Plane.T w x₀ - 3*τ/4

theorem Cut.frame_time (c : Cut b J i) (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (y : Plane) :
    baseTime w x₀ τ + τ/8 ≤ c.H y ∧
      ∀ t ∈ Icc (baseTime w x₀ τ) (c.H y), t / (1+i.d y) ∈ Icc (Plane.T w x₀-τ) c.S := by
  have ht := hτ.trans hT
  have hd : 0 ≤ δ := (norm_nonneg _).trans (i.slope.trans i.radius)
  have sm : δ ≤ 1/12 := by
    apply le_of_mul_le_mul_left _ ht
    linarith
  have pos := i.positive sm y
  have d : |i.d y| ≤ 10*δ := (modes_bounds i.slope i.z y).1.trans (by linarith [i.radius])
  have shift : |c.S*i.d y| ≤ τ/8 := by
    rw [abs_mul,abs_of_pos c.source.positive]
    have top : c.S ≤ 2*Plane.T w x₀ := by linarith [c.cap_time.2]
    linarith [mul_le_mul top d (abs_nonneg _) (by positivity)]
  have h₁ : (Plane.T w x₀ - τ)*i.d y ≤ τ/4 := by
    linarith [mul_le_mul (show Plane.T w x₀ - τ ≤ Plane.T w x₀ by linarith)
      d (abs_nonneg _) ht.le, mul_le_mul_of_nonneg_left (le_abs_self (i.d y)) (sub_nonneg.mpr hT.le)]
  constructor
  · unfold baseTime Cut.H cap
    linarith [c.cap_time.1,(abs_le.mp shift).1]
  · intro t ht
    constructor
    · rw [le_div_iff₀ pos]
      unfold baseTime at ht
      linarith [ht.1]
    · exact (div_le_iff₀ pos).mpr ht.2

variable [FiniteDimensional ℝ E]

theorem FrameData.flat_bound (b : FrameData g N center radius τ)
    (orig : WeakPerturbation N per center radius J) (hδ : 0 < δ) :
    b.ξ J (flat hδ) ≤ 100 * (b.C * size N center radius J) := by
  have h := FullShear.Aug.enlarge orig b.win.left b.win.right
  have hw := weak b.win.smooth b.win.far (flat hδ).smooth
    (modes_periodic (coeff (flat hδ).κ (flat hδ).p (flat hδ).z)) N
  have hz : FullShear.Aug.size N per 0 b.win.R (jets b.win.χ (flat hδ).d) = 0 := by
    have he : (flat hδ).d = modes 0 := by
      rw [flat_d]
      ext y
      simp [modes]
    simp [he,FullShear.Aug.size,FullShear.Aug.mass,jets_zero]
  have hh := FullShear.Aug.size_pair_le h hw
  rw [hz,add_zero,← FullShear.Aug.size_invariant orig h] at hh
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh b.pos.le) (by norm_num)

/-- For a fixed frame, the tolerance on all graph errors can be made
arbitrarily small before selecting a clock or a datum. -/
def Produces (b : FrameData g N center radius τ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ δ₀ η : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1/12 ∧ 0 < η ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ J : Init E, WeakPerturbation N per center radius J →
    size N center radius J ≤ η → ∀ i : Parameter δ, b.ξ J i ≤ α ∧ Nonempty (Cut b J i)

set_option maxHeartbeats 4900000 in
theorem construct (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    ∃ (g : Setup A D B Ω f w x₀ ℓ) (σ : ℝ), 0 < σ ∧ σ < Plane.T w x₀ ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ σ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ center radius : ℝ,
        ∃ b : FrameData g N center radius τ, Produces b := by
  have aug := FullShear.Aug.symmetric sys dCoeff kCoeff (P (w x₀)) (P_symm _)
  have profile := FullShear.Aug.profile sys prof dCoeff kCoeff (P (w x₀)) (P_sep _)
  have normalization : (ℓ.comp FullShear.Aug.physical)
      (deriv (FullShear.Aug.lift (W := W) ∘ f) x₀) = 1 := by
    rw [FullShear.Aug.deriv_lift prof.smooth]
    simp [unit]
  obtain ⟨g,first⟩ := aug.strong_order_native3_graphs profile _ normalization
  obtain ⟨d,σ,outer,hd,ho,so,hσ,hT,run⟩ := first per per_pos
  refine ⟨g,σ,hσ,hT,?_⟩
  intro τ hτ short
  obtain ⟨N₀,high⟩ := run τ hτ short
  refine ⟨N₀,?_⟩
  intro N hN center radius
  obtain ⟨ρ₀,L,hρ₀,_,propagate⟩ := tail_radius sys prof dCoeff kCoeff (P (w x₀))
    (P_symm _) per_pos (|center|+radius) (2*Plane.T w x₀)
  obtain ⟨win⟩ := window (w x₀) L (2*Plane.T w x₀) center radius
  obtain ⟨H,ρ,Dext,hH,hΩ,hρ,small,η,C,_,_,_,_,_,hη,hC,_,_,_,_,_,solve⟩ := high N hN 0 win.R
  let b : FrameData g N center radius τ :=
    ⟨L,win,d,ρ,Dext,outer,H,C,hC,hd,hρ,small,hH,hΩ,ho,so⟩
  refine ⟨b,?_⟩
  intro α hα
  let tol := min (η/2) (α/(200*C))
  have tol_pos : 0 < tol := by unfold tol; positivity
  obtain ⟨δ₀,hδ₀,narrow,clocks⟩ := win.uniformly_small N tol_pos hρ₀
  refine ⟨δ₀,tol,hδ₀,narrow,tol_pos,?_⟩
  intro δ _ less J orig smallJ i
  obtain ⟨hw,sizew,vw,forward⟩ := clocks i.κ (i.radius.trans less) i.p i.slope i.z
  have tol_sum : size N center radius J +
      size N 0 win.R (jets win.χ i.d) ≤ 2*tol := by
    rw [two_mul tol]
    exact add_le_add smallJ sizew.le
  obtain ⟨paired,control⟩ := FullShear.Aug.small_pair orig hw win.left win.right tol_sum
  have under : 2*tol ≤ η := by linarith [show tol ≤ η/2 from min_le_left _ _]
  have data : WeakPerturbation N per 0 win.R (liftedData J win.χ i.d) := paired
  have mass : size N 0 win.R (liftedData J win.χ i.d) ≤ 2*tol := control
  constructor
  · have beta := (le_div_iff₀ (by positivity : 0 < 200*C)).mp
      (show tol ≤ α/(200*C) from min_le_right _ _)
    change 100*(C*size N 0 win.R (liftedData J win.χ i.d)) ≤ α
    linarith [mul_le_mul_of_nonneg_left mass hC.le]
  obtain ⟨S,F,cap_time,err,periodic,trace,_,states,cont,eqn,_,right,life,_,_,atlas,⟨graph⟩⟩ :=
    solve _ data (mass.trans under)
  have src : Native A D (w x₀) f J win.χ i.d g.ref.width H S F :=
    ⟨life.1,periodic,trace,states,cont,eqn,right,atlas⟩
  have capS : S ≤ 2*Plane.T w x₀ := by linarith [cap_time.2]
  have stay (x) (hx : time 2 x ∈ Ico 0 S) : F x ∈ JΩ D B Ω := hΩ (states x hx)
  have init := FullShear.Aug.passive_initial src.positive win.smooth i.smooth src.trace src.continuous
  have transport := FullShear.Aug.clock_transport src.interior
  have passive := FullShear.Aug.passive_continuous src.continuous
  have tiny (x) (hx : time 2 x ∈ Ico 0 S) : ‖FullShear.Aug.passive (F x)‖ ≤ ρ₀ := by
    apply bound passive transport hρ₀ _ hx
    intro y hy
    rw [init y hy]
    exact vw y
  have far := propagate capS right periodic stay (src.tail prof.smooth.continuous orig) tiny
  have perD := modes_periodic (coeff i.κ i.p i.z)
  have physical := src.project win.smooth i.smooth forward perD hΩ win.near capS far
  have core (x) (hx : time 2 x ∈ Ico 0 S) (hl : |longitudinal 2 x| ≤ L) :
      dCoeff (FullShear.Aug.passive (F x)) = i.d (transverse x) ∧
      kCoeff (FullShear.Aug.passive (F x)) = FullCurrent.slope i.d x := by
    obtain ⟨a,k⟩ := readout passive transport init hx (win.near x hl ⟨hx.1,hx.2.le.trans capS⟩)
    exact ⟨add_left_cancel a,k⟩
  have regular := (physical_tilted right stay core far).push
    (i.smooth.of_le (by simp)) (i.positive (less.trans narrow))
  exact ⟨⟨S,F,cap_time,err,src,physical,regular,far,graph⟩⟩

end
end Cusp.FullClock

#print axioms Cusp.FullClock.construct

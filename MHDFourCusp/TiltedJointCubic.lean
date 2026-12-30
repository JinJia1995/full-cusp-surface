import MHDFourCusp.TiltedJointFiber

/-!
# The signed physical cube root on every contact fibre

Neither a terminal jet, a terminal curvature assumption nor a
post-contact solution is an input. The pressure gauge fixes the
normalization of the first state derivative. The nonnegative spacing
has a quadratic zero, giving a cubic position with positive coefficient.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open MaterialShrink (samples)
open scoped ContDiff

variable {a b : Strip.Point 2} {s₀ T ε : ℝ} {i : Family} {m : ℝ → ℝ}
  {G : Icc a b → ℝ} {J : ℝ → Icc a b → ℝ}

theorem zero_inside {d Δ : ℝ} (h : LastSpacing i ε s₀ T J m G)
    (hT : s₀ < T) (he : 0 < ε) (hd : 0 < d) (hΔ : 0 < Δ)
    (hl : a 0 ≤ -(Δ*ε^2)) (hr : Δ*ε^2 ≤ b 0)
    (hsmall : fastFactor i*(51/49)*ε^47 < d*Δ^2)
    (floor : ∀ z : Icc a b, d*(z.val 0)^2 ≤ J s₀ z)
    {z : Icc a b} (hz : G z = 0) : (0:ℝ) ∈ span z := by
  have hw : d*(z.val 0)^2 < d*(Δ*ε^2)^2 := by
    have h₁ := h.zero_label hT he hz (floor z)
    have h₂ := mul_lt_mul_of_pos_right hsmall (pow_pos he 4)
    linarith only [h₁,h₂]
  have h₂ := lt_of_mul_lt_mul_left hw hd.le
  have h₃ : |z.val 0| < Δ*ε^2 := abs_lt_of_sq_lt_sq h₂ (by positivity)
  obtain ⟨lo,hi⟩ := abs_lt.mp h₃
  exact ⟨sub_neg.mpr (hl.trans_lt lo),sub_pos.mpr (hi.trans_le hr)⟩

variable {X D κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {L : Strip.Point 2 →L[ℝ] D} {e : κ → D} {t n : κ} {f : D → Frame.Q (Fin 2) X}

/-- All functions in this statement refer to the same label, including
the inverse and both error terms of the signed expansion. -/
def CubicAt (P : Icc a b → ℝ) (Z R : Icc a b → X) (A : Icc a b → ℝ)
    (ℓ : X →L[ℝ] ℝ) (z : Icc a b) : Prop :=
  0 < A z ∧ ℓ (R z) = 1 ∧ R z ≠ 0 ∧
  ∃ V ∈ 𝓝 (0:ℝ), V ⊆ span z ∧ StrictMonoOn (P ∘ line z) V ∧
    ∃ U : ℝ → X, (∀ x ∈ V, U (P (line z x)) = Z (line z x)) ∧
      ∃ K > (0:ℝ), ∀ᶠ y in 𝓝[≠] (P z),
        CubeTrace.Expansion V (P ∘ line z) U 0 (A z / 6) K (Z z) (R z) y

theorem cubic_of_traces {φ : ℝ → Icc a b → ℝ} {B₀ C : ℝ}
    (h : LastSpacing i ε s₀ T (spacingJet a b L e t f []) m G)
    (hT : s₀ < T) (hn : L (Pi.single 0 1) = e n)
    (near : ∀ s ∈ Ico s₀ T, ∀ y : Icc a b,
      ∀ᶠ x in 𝓝 (s • e t + L y.val), ContDiffAt ℝ ∞ f x)
    (jets : ∀ β : List κ, β.length ≤ 12 → ∃ g : Icc a b → Frame.Q (Fin 2) X,
        Continuous g ∧ TendstoUniformly (samples a b L e t f β) g (𝓝[<] T) ∧
        (∀ s ∈ Ico s₀ T, ∀ y, ‖g y - samples a b L e t f β s y‖ ≤ (B₀+1)*(T-s)) ∧
        ∀ y, ‖g y - samples a b L e t f β s₀ y‖ ≤ ε^5)
    (hc : ∀ s ∈ Ico s₀ T, Continuous (φ s))
    (hspeed : ∀ s ∈ Ico s₀ T, ∀ y, ∃ v, HasDerivAt (fun u => φ u y) v s ∧ |v| ≤ C)
    (graph : ∀ s ∈ Ico s₀ T, ∀ z : Icc a b, ∀ x ∈ span z,
      HasDerivAt (φ s ∘ line z) (spacingJet a b L e t f [] s (line z x)) x)
    (ℓ : X →L[ℝ] ℝ)
    (gauge : ∀ s ∈ Ico s₀ T, ∀ y, ℓ (samples a b L e t f [n] s y).1 = 1)
    (inside : ∀ z, G z = 0 → (0:ℝ) ∈ span z)
    (curve : ∀ z, ε^5 < spacingJet a b L e t f [n,n] s₀ z) :
    ∃ (P : Icc a b → ℝ) (Z R : Icc a b → X) (A : Icc a b → ℝ),
      Continuous P ∧ Continuous Z ∧ Continuous R ∧ Continuous A ∧
      TendstoUniformly φ P (𝓝[<] T) ∧
      TendstoUniformly (fun s y => (samples a b L e t f [] s y).1) Z (𝓝[<] T) ∧
      TendstoUniformly (fun s y => (samples a b L e t f [n] s y).1) R (𝓝[<] T) ∧
      TendstoUniformly (spacingJet a b L e t f [n,n]) A (𝓝[<] T) ∧
      (∃ z, G z = 0) ∧ ∀ z, G z = 0 → CubicAt P Z R A ℓ z := by
  obtain ⟨P,cP,lP,_⟩ := position_limit hT hc hspeed
  obtain ⟨u,cu,lu,_⟩ := jets [] (by simp)
  obtain ⟨v,cv,lv,_⟩ := jets [n] (by simp)
  obtain ⟨w,cw,lw,_,dw⟩ := jets [n,n] (by simp)
  obtain ⟨r,cr,lr,_⟩ := jets [n,n,n] (by simp)
  let j := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) X)
  let p := ContinuousLinearMap.fst ℝ X (Normal.Geometry (Fin 2) × Normal.State (Fin 2) X)
  have eq (y) : j (u y) = G y :=
    tendsto_nhds_unique ((j.continuous.tendsto _).comp (lu.tendsto_at y)) (h.limit.tendsto_at y)
  obtain ⟨z₀,hz₀,_⟩ := h.contact
  refine ⟨P,p ∘ u,p ∘ v,j ∘ w,cP,p.continuous.comp cu,p.continuous.comp cv,j.continuous.comp cw,
    lP,p.uniformContinuous.comp_tendstoUniformly lu,p.uniformContinuous.comp_tendstoUniformly lv,
    j.uniformContinuous.comp_tendstoUniformly lw,⟨z₀,hz₀⟩,?_⟩
  intro z hz
  have hi := inside z hz
  have hI : span z ∈ 𝓝 (0:ℝ) := isOpen_Ioo.mem_nhds hi
  have hcurv : 0 < j (w z) := by
    let q := w z - samples a b L e t f [n,n] s₀ z
    have hd : |j (w z) - spacingJet a b L e t f [n,n] s₀ z| ≤ ε^5 := by
      rw [← Real.norm_eq_abs]
      exact (norm_fst_le q.2.1).trans ((norm_fst_le q.2).trans ((norm_snd_le q).trans (dw z)))
    linarith only [(abs_le.mp hd).1,curve z]
  have unit : ℓ (p (v z)) = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((ℓ.comp p).continuous.tendsto _).comp (lv.tendsto_at z)) tendsto_const_nhds ?_
    filter_upwards [Ico_mem_nhdsLT hT] with s hs using gauge s hs z
  have dx (x) (hx : x ∈ span z) : HasDerivAt (P ∘ line z) (j (u (line z x))) x := by
    rw [eq]
    refine hasDerivAt_of_tendstoUniformlyOn (s := span z) (g' := G ∘ line z) isOpen_Ioo
      (h.limit.comp (line z)).tendstoUniformlyOn ?_ (fun a _ => (lP.comp (line z)).tendsto_at a) hx
    filter_upwards [Ico_mem_nhdsLT hT] with s hs using graph s hs z
  have du := fun x (hx : x ∈ span z) => along hT hn near lu lv hx
  have dv := fun x (hx : x ∈ span z) => along hT hn near lv lw hx
  have dw' := fun x (hx : x ∈ span z) => along hT hn near lw lr hx
  obtain ⟨V,hV,hsub,hm,U,hU,M,hM,exp⟩ := TerminalTrace.trace (X := P ∘ line z)
    (J := j ∘ u ∘ line z) (J₁ := j ∘ v ∘ line z) (J₂ := j ∘ w ∘ line z) (J₃ := j ∘ r ∘ line z)
    (Z := p ∘ u ∘ line z) (Z₁ := p ∘ v ∘ line z) (Z₂ := p ∘ w ∘ line z)
    hI dx (fun x hx => j.hasFDerivAt.comp_hasDerivAt x (du x hx))
    (fun x hx => j.hasFDerivAt.comp_hasDerivAt x (dv x hx))
    (fun x hx => j.hasFDerivAt.comp_hasDerivAt x (dw' x hx))
    (j.continuous.comp_continuousOn (cr.comp_continuousOn (line_cont z)))
    (by simp only [Function.comp_apply,line_zero,eq,hz])
    (fun x _ => (h.nonneg _).trans_eq (eq (line z x)).symm)
    (by simpa only [Function.comp_apply,line_zero] using hcurv)
    (fun x hx => p.hasFDerivAt.comp_hasDerivAt x (du x hx))
    (fun x hx => p.hasFDerivAt.comp_hasDerivAt x (dv x hx))
    (p.continuous.comp_continuousOn (cw.comp_continuousOn (line_cont z)))
  have hnz : p (v z) ≠ 0 := by intro he; rw [he,map_zero] at unit; exact zero_ne_one unit
  refine ⟨hcurv,unit,hnz,V,hV,hsub,hm,U,hU,M,hM,?_⟩
  simpa only [Function.comp_apply,line_zero] using exp

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

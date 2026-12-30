import MHDFourCusp.TiltedJointMixedData
import MHDFourCusp.TiltedJointFineSigned
import MHDFourCusp.TiltedRowTopFlux

/-!
# Paying the mixed image in the physical current

The four estimates are paired with the same weak test before adding
them. The single inverse amplitude in the derivative bound is cancelled
by the derivative of the actual pulled spacing. No leading coefficient
is needed for this image.
-/
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (Axis D dy HasD)
open Divergence (dt)
open LowerMaterial
open Recovery.Product
open StripNorm (topWords)
open scoped ContDiff

def mixedSourceCost (N : ℕ) (U P G C₁ C₂ C₃ Γ : ℝ) :=
  5*P^2 * ((G*(1+P))*C₁ + (1+P)*((2:ℝ)^N*((Γ+Γ)*C₁)) +
    (3*C₃ + (1+P)*((2:ℝ)^N*(C₂*U))))

private theorem mixed_scalar {N : ℕ} {m ε S U P G F a g C₁ C₂ C₃ Γ : ℝ}
    (hm : 0 < m) (hm₁ : m ≤ 1) (he : 0 < ε) (he₁ : ε ≤ 1) (hs : 0 ≤ S)
    (hu : 0 ≤ U) (hp : 0 ≤ P) (hg : |g| ≤ G) (hf : 0 ≤ F) (hf₁ : F ≤ 1+P)
    (ha : |a| ≤ 1) (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hc₃ : 0 ≤ C₃) (hΓ : 0 ≤ Γ) :
    let Z := 5*P^2*S
    let B := C₁/ε*S
    m^(-(7/10:ℝ))*(Z*((|g| * F)*B)) +
      F*(m^(-(1/10:ℝ))*(Z*((2:ℝ)^N*((Γ+Γ)*B)))) +
      |a| *(m^(-(1/2:ℝ))*(Z*(3*C₃*S)) +
        m^(-(2/5:ℝ))*(Z*((1+P)*((2:ℝ)^N*(C₂*U))/ε*S))) ≤
      m^(-(4/5:ℝ)) * mixedSourceCost N U P G C₁ C₂ C₃ Γ / ε * S^2 := by
  intro Z B
  have hG := (abs_nonneg _).trans hg
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have h₀ : 3*C₃*S ≤ 3*C₃/ε*S := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ he).mpr (mul_le_of_le_one_right (by positivity) he₁)) hs
  have h₁ : m^(-(7/10:ℝ)) ≤ m^(-(4/5:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by norm_num)
  have h₂ : m^(-(1/10:ℝ)) ≤ m^(-(4/5:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by norm_num)
  have h₃ : m^(-(1/2:ℝ)) ≤ m^(-(4/5:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by norm_num)
  have h₄ : m^(-(2/5:ℝ)) ≤ m^(-(4/5:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by norm_num)
  calc
    _ ≤ m^(-(4/5:ℝ))*(Z*((G*(1+P))*B)) +
        (1+P)*(m^(-(4/5:ℝ))*(Z*((2:ℝ)^N*((Γ+Γ)*B)))) +
        1*(m^(-(4/5:ℝ))*(Z*(3*C₃/ε*S)) +
          m^(-(4/5:ℝ))*(Z*((1+P)*((2:ℝ)^N*(C₂*U))/ε*S))) := by
      gcongr
    _ = _ := by unfold mixedSourceCost Z B; ring

private theorem mixed_payment {m ε S W D T H G P A : ℝ} {N : ℕ}
    (hm : 0 < m) (he : 0 < ε) (hT : 0 ≤ T) (hp : 0 ≤ P)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hD' : D ≤ N) (hH : |H| ≤ G*(P*ε))
    (hW : W ≤ A*(2*(6*P*(m^(-(4/5:ℝ))*T/ε*S^2)))) :
    2 * D * |H| * W ≤ m^(-(4/5:ℝ)) * (2*N*G*P*(A*(2*(6*P*T))))*S^2 := by
  calc
    _ ≤ 2*(N:ℝ)*(G*(P*ε))*(A*(2*(6*P*(m^(-(4/5:ℝ))*T/ε*S^2)))) := by
      exact mul_le_mul_of_nonneg_left hW (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
    _ = _ := by field_simp; ring

variable {k : Cut} {w : RowBounds} {x : Point} {m ε M L P A : ℝ}

theorem compression_le (r : (k.row w x m ε M L P A).Regular) :
    |k.compression x| ≤ w.lapse*(P*ε) := by
  obtain ⟨hg,h₀,_,_⟩ := r.clock.self_of_nhds
  have hF : HasD x dt k.F (k.g x • dt) := by
    simpa only [F,affineClock,add_zero] using
      (PressureRows.clockChange_time k.t dt k.g x hg r.time h₀).add (HasD.const x dt k.d₀)
  have hv : k.q.Valid (k.F x) := r.smooth.valid
  have h := (HasD.eval (hv.J_D dt).diff (k.g x • dt)).comp
    (z := x) (a := dt) (f := k.F) hF
  have heq : D dt (k.q.J ∘ k.F) x = k.g x * D dt k.q.J (k.F x) := by
    simpa only [D,map_smul,smul_eq_mul] using h.value
  have htJ : Top.dJ k.q (k.F x) .t = D dt k.q.J (k.F x) :=
    PressureEnergy.partial_eq (hv.J_D dt).diff .t
  have hJ : |Top.dJ k.q (k.F x) .t| ≤ P*ε := r.physical.dJ .t (by nofun)
  change |-D dt (k.q.J ∘ k.F) x| ≤ w.lapse*(P*ε)
  rw [abs_neg,heq,abs_mul,← htJ]
  exact mul_le_mul r.lapse_le hJ (abs_nonneg _) ((abs_nonneg _).trans r.lapse_le)

private theorem mixed_coefficient (r : (k.row w x m ε M L P A).Regular) (i : Axis) :
    let b := Top.c k.q (k.F x)
    ‖-(clockρ b (k.a x) • b.C i) + b.d i • clockC b (k.a x)‖ ≤ 6*P := by
  intro b
  have hρ : |clockρ b (k.a x)| ≤ 2 := rho_small (c := b) r.drift r.tilt
  have hC : ‖clockC b (k.a x)‖ ≤ 2*(1*P) :=
    (norm_sum_le _ _).trans (axis_two fun j => scalar_le (axis_small r.tilt j) (r.physical.C j))
  have hd : |b.d i| ≤ 2 := (r.drift i).trans (by norm_num)
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have hCi : ‖b.C i‖ ≤ P := r.physical.C i
  exact (add_le_add (scalar_le hρ hCi) (scalar_le hd hC)).trans_eq (by ring)

def mixedWordCost (N : ℕ) (U P G A C₁ C₂ C₃ Γ : ℝ) :=
  |2*(N:ℝ)*G*P*(A*(2*(6*P*mixedSourceCost N U P G C₁ C₂ C₃ Γ)))|

private theorem mixed_word (r : (k.row w x m ε M L P A).Regular)
    {C₁ C₂ C₃ Γ : ℝ} (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hc₃ : 0 ≤ C₃) (hΓ : 0 ≤ Γ)
    (h₁ : Composition k.N k.N w.region w.low C₁ (ValueRate.rhs (symbols w.e)))
    (h₂ : Composition k.N k.N w.region w.low C₂ (fderiv ℝ (ValueRate.rhs (symbols w.e))))
    (h₃ : ProjectedBounds w.e (LowerMatrix.normalized ε (state k.q (k.F x))) C₃)
    (hg : ∀ β : Word, 0 < β.length → β.length ≤ k.N →
      ‖jet β (clockScalar (F := State × ℝ) k.g) x‖ ≤ Γ)
    (ha : ∀ i : Axis, ∀ β : Word, 0 < β.length → β.length ≤ k.N →
      ‖jet β (clockScalar (F := State × ℝ) (fun z => -k.a z i)) x‖ ≤ Γ)
    (hN : 23 ≤ k.N) {α : Word} (hn : α.length = k.N) :
    let d := k.row w x m ε M L P A
    d.topWeight α * k.mixedWork α x ≤
      d.fee (mixedWordCost k.N w.low P w.lapse A C₁ C₂ C₃ Γ) := by
  intro d
  by_cases htime : none ∈ α
  · let T := mixedSourceCost k.N w.low P w.lapse C₁ C₂ C₃ Γ
    let Z := k.Z α x
    let p := k.F x
    let U := 5*P^2*d.S
    let B := C₁/ε*d.S
    let V := fixedVMap (k.q.V p)
    let b := Top.c k.q p
    let E := k.mixedSource α x
    let Y := m^(-(4/5:ℝ))*T/ε*d.S^2
    have hP : 0 ≤ P := zero_le_one.trans r.physical.one
    have hG : 0 ≤ w.lapse := (abs_nonneg _).trans r.lapse_le
    have hA : 0 ≤ A := (norm_nonneg (d.f.A d.p)).trans r.metric
    have hlow : 0 ≤ w.low := zero_le_one.trans r.low_one
    have he : 0 < ε := r.amp
    have hm : 0 < m := r.lower
    have hT : 0 ≤ T := by unfold T mixedSourceCost; positivity
    have hY : 0 ≤ Y := by unfold Y; positivity
    have hU : 0 ≤ U := mul_nonneg (by positivity) d.S_nonneg
    have hB : 0 ≤ B := mul_nonneg (div_nonneg hc₁ he.le) d.S_nonneg
    have hlen := List.length_pos_of_mem htime
    have hp := NativeData.top_power (show 23 ≤ α.length by omega)
    have hcol : k.W α p = StripNorm.column (pulledStateJet k.q k.F α x) :=
      Top.entranceWordColumn_at k.q k.t k.d₀ k.g α x r.time r.inverse
    have hZ : m^power α*(Real.sqrt (k.q.J p)*‖Z‖) ≤ U := by
      change m^power α*(Real.sqrt (k.q.J p)*‖b.Z (k.W α p)‖) ≤ U
      rw [hcol,← mul_assoc]
      exact (scaled_word_Y_Z_test_bounds k.q k.F x α k.N m ε P hm he.le r.amp_le
        (hm.le.trans r.min) r.spacing hlen hn.le r.physical).2
    have hR := (primal_native_rate k.q k.F x w.e w.region k.N m ε w.low C₁ hm r.min
      r.spacing he r.amp_le r.low_one r.units r.state_smooth r.center r.test.regular
      h₁ r.low_jets).2
    have hlin := entrance_projected_lower_pair k.q k.F x w.e α k.N m ε C₃ ‖Z‖ U
      hm he r.amp_le r.units r.min r.spacing hlen hn.le hc₃ (norm_nonneg _) hU
      (d.normalized_eigen r).vector hZ h₃
    have hnon := d.mixed_nonlinear_pair r hc₂ h₂ (List.ne_nil_of_mem htime) hn.le hp
      (norm_nonneg Z) hU hZ
    have hE (i : Axis) : m^(2*power α)*(‖Z‖ * ‖E i‖) ≤ Y := by
      have hside := entrance_mixed_side_pair k.q k.t k.d₀ k.g x i α k.N m B ‖Z‖ U
        hm (r.min.trans r.spacing) r.min htime hp hn.le (norm_nonneg _) hU hZ hR
      have hhits := entrance_mixed_clock_hits_pair k.q k.t k.d₀ k.g x i α k.N m Γ Γ B ‖Z‖ U
        hm (r.min.trans r.spacing) r.min htime hp hn.le hΓ hΓ hB (norm_nonneg _) hU hZ
        hg (ha i) hR
      exact (mixed_component_pair m (power α) ‖Z‖ (k.a x i) _ _ _ _ _ _ _ V _ hm
        (norm_nonneg _) hside hhits hlin hnon).trans
          (mixed_scalar (N := k.N) hm (r.min.trans r.spacing) he r.amp_le d.S_nonneg
            hlow hP r.lapse_le (norm_nonneg V) (d.mixed_fixedV r) (axis_small r.tilt i)
            hc₁ hc₂ hc₃ hΓ)
    have hW : m^(2*power α)*|Top.A k.q p Z (k.mixedImage α x)| ≤ A*(2*(6*P*Y)) :=
      (mixed_image_pair b (k.a x) E (Top.A k.q p) Z m (power α) A hm hA
        (fun _ => Y) (d.form_top r) hE).trans (mul_le_mul_of_nonneg_left (axis_two fun i =>
          mul_le_mul_of_nonneg_right (mixed_coefficient r i) hY) hA)
    unfold mixedWork
    rw [mul_left_comm]
    refine (mixed_payment hm he hT hP hA (Nat.cast_nonneg _) (d.count_top hn none)
      (compression_le r) hW).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_abs_self _) (Real.rpow_nonneg hm.le _)) (sq_nonneg _)
  · simp only [mixedWork,count,List.count_eq_zero_of_not_mem htime,Nat.cast_zero,mul_zero,zero_mul]
    exact d.fee_nonneg r (abs_nonneg _)

/-- The cost of the entire mixed image is integrable. It is uniform
over all cuts with the same profile and normalized compact set. -/
theorem mixed_family (b : NativeData.TopBasis) (n : NativeData.TopOrder) (P : ℝ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) {X : Set Point}
    (hK : IsCompact b.K) (hr : ∀ z ∈ b.K, (symbols b.e).RegularAt z)
    (hX : IsCompact X) (hu : 1 ≤ n.U) (hn : 23 ≤ n.N) :
    ∃ C, 0 ≤ C ∧ ∀ ψ, Ξ.Mem ψ → ∀ (k : Cut) (w : RowBounds) (x : Point) (m ε M L A : ℝ),
      let d := k.row w x m ε M L P A
      d.basis = b → d.order = n → k.t = t → k.g = lowerLapse ψ ε → x ∈ X →
      d.Regular → (∑ α ∈ topWords Index k.N, d.topWeight α * k.mixedWork α x) ≤ d.fee C := by
  obtain ⟨C₁,hc₁,h₁⟩ := primal_composition b.e b.K n.N n.U hK hr hu
  obtain ⟨C₂,hc₂,h₂⟩ := composition n.N n.N hK (zero_le_one.trans hu)
    (f := fderiv ℝ (ValueRate.rhs (symbols b.e)))
    (fun z hz => (ValueRate.rhs_smooth (hr z hz)).fderiv_right (m := ∞) (by simp))
  obtain ⟨C₃,hc₃,h₃⟩ := projected_bounds_uniform b.e hK hr
  obtain ⟨Γ,hΓ,hclock⟩ := mixed_clock_family t Ξ n.N hX
  let T := mixedWordCost n.N n.U P b.G b.A C₁ C₂ C₃ Γ
  have ht : 0 ≤ T := abs_nonneg _
  refine ⟨(topWords Index n.N).card*T,by positivity,?_⟩
  intro ψ hmem k w x m ε M L A d hb ho hk hg hx r
  subst b n t
  have hc := hclock ψ hmem ε r.amp r.amp_le x hx
  rw [← hg] at hc
  have he := h₃ _ r.center r.smooth.valid.ambient (d.normalized_eigen r)
  have hΓ' := mul_le_of_le_one_left hΓ r.amp_le
  exact d.fee_sum _ r ht (fun _ hα => mixed_word r hc₁ hc₂ hc₃ hΓ h₁ h₂ he
    (fun β hp hl => (hc.1 β hp hl).trans hΓ')
    (fun i β _ hl => (hc.2 i β hl).trans hΓ') hn (StripNorm.mem_topWords.mp hα)) le_rfl

theorem mixed_uniform (b : NativeData.TopBasis) (n : NativeData.TopOrder) (P : ℝ)
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) {X : Set Point}
    (hK : IsCompact b.K) (hr : ∀ z ∈ b.K, (symbols b.e).RegularAt z)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) (hu : 1 ≤ n.U) (hn : 23 ≤ n.N) :
    ∃ C, 0 ≤ C ∧ ∀ (k : Cut) (w : RowBounds) (x : Point) (m ε M L A : ℝ),
      let d := k.row w x m ε M L P A
      d.basis = b → d.order = n → k.t = t → k.g = lowerLapse ψ ε → x ∈ X →
      d.Regular → (∑ α ∈ topWords Index k.N, d.topWeight α * k.mixedWork α x) ≤ d.fee C := by
  obtain ⟨C,hC,h⟩ := mixed_family b n P t (.fixed ψ hψ) hK hr hX hu hn
  exact ⟨C,hC,h ψ (ClockProfiles.fixed_mem ψ hψ)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.compression_le
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.mixed_uniform

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.mixed_family

import MHDFourCusp.WeakEstimate

/-!
# Time derivatives at fixed label from the original bootstrap

All estimates in this file are local to a chart point. The constants are
uniform on a compact subset K of the oblique states. The only high derivatives
in the input are the time derivatives of the weak components W. Write η for
their scale, with 0 ≤ η ≤ ε ≤ 1. In the application η = ε^p.

For a smooth function a of the state, the time derivative of a(U) is a
sum of smooth coefficients times W. This gives an induction over the order
of differentiation, with no use of the reciprocal spacing. We then use the
equations for the spacing and the main amplitude to do the same for them.
-/
set_option autoImplicit false

namespace MHDFourCusp.PureTime
open Set Filter Topology MHD MHD.PlaneEquations
open Commuted (T Jet)
open scoped ContDiff
noncomputable section

/-- All quantities in `ip:bootstrap` needed at one point of one strip.
The assumption concerning weak waves only covers foreign families. -/
structure Input (K : Set State) (N : ℕ) (B : ℝ) where
  i : Family
  U : Field
  X : Scalar
  q : Point
  b : ℝ
  ε : ℝ
  η : ℝ
  nonneg : 0 ≤ η
  small : η ≤ ε
  upper : ε ≤ 1
  sol : SolutionAt b U (Interaction.graph X q)
  ray : CharacteristicAt i U X q
  smoothU : ContDiffAt ℝ ∞ U (Interaction.graph X q)
  smoothX : ContDiffAt ℝ ∞ X q
  state : pulled U X q ∈ K
  J0 : |Interaction.spacing X q| ≤ B
  v0 : |amplitude i U X q| ≤ B * ε
  W0 : ∀ j, j ≠ i → ∀ m ≤ N, |T m (weak i U X j) q| ≤ B * η

variable {K : Set State} {N n m : ℕ} {B C H : ℝ}

namespace Input

variable (d : Input K N B)

def V := pulled d.U d.X
def J := Interaction.spacing d.X
def v := amplitude d.i d.U d.X
def W := weak d.i d.U d.X

theorem eps_nonneg : 0 ≤ d.ε := d.nonneg.trans d.small
theorem eta_le : d.η ≤ 1 := d.small.trans d.upper

theorem graph_smooth : ContDiffAt ℝ ∞ (Interaction.graph d.X) d.q :=
  contDiffAt_fst.prodMk d.smoothX

theorem V_smooth : ContDiffAt ℝ ∞ d.V d.q := d.smoothU.comp d.q d.graph_smooth

theorem J_smooth : ContDiffAt ℝ ∞ d.J d.q :=
  (d.smoothX.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem v_smooth : ContDiffAt ℝ ∞ d.v d.q := by
  have hd := (d.smoothU.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : Point)))
  exact d.J_smooth.mul ((((magnetosonicRow_smooth d.i d.sol.admissible).comp _
    d.smoothU).clm_apply hd).comp d.q d.graph_smooth)

theorem waves (hB : 0 ≤ B) (hn : n ≤ N) (j : Family) : Jet n d.q (d.W j) (B * d.η) := by
  by_cases hj : j = d.i
  · subst j
    rw [W, weak_self]
    refine ⟨contDiffAt_const,fun m _ => ?_⟩
    have hz (m : ℕ) : T m (fun _ => (0:ℝ)) = fun _ => 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Commuted.T_succ,ih]; funext; simp [Commuted.D]
    rw [hz,abs_zero]
    exact mul_nonneg hB d.nonneg
  · exact ⟨(d.ray.transport d.sol hj d.smoothU d.smoothX).smoothW,
      fun m hm => d.W0 j hj m (hm.trans hn)⟩

theorem near : ∀ᶠ z in 𝓝 d.q,
    CharacteristicAt d.i d.U d.X z ∧ SolutionAt d.b d.U (Interaction.graph d.X z) :=
  d.ray.near.and (d.graph_smooth.continuousAt.eventually d.sol.near)

end Input

def SmoothState (a : State → ℝ) : Prop := ∀ u ∈ oblique, ContDiffAt ℝ ∞ a u

/-- The undifferentiated coefficient of Wⱼ when differentiating a(U)
along the i-rays. -/
def next (a : State → ℝ) (i j : Family) (u : State) :=
  fderiv ℝ a u (column j u) * (eigenvalue i u - eigenvalue j u)

theorem SmoothState.next {a : State → ℝ} (ha : SmoothState a) (i j : Family) :
    SmoothState (next a i j) := by
  intro u hu
  exact (((ha _ hu).fderiv_right (m := ∞) (by simp)).clm_apply (column_smooth j hu)).mul
    ((eigenvalue_smooth i hu).sub (eigenvalue_smooth j hu))

theorem differentiate (d : Input K N B) {a : State → ℝ} (ha : SmoothState a) :
    Commuted.D (1,0) (a ∘ d.V) =ᶠ[𝓝 d.q]
      fun z => ∑ j, (next a d.i j ∘ d.V) z * d.W j z := by
  filter_upwards [d.near] with z h
  obtain ⟨hr,hu⟩ := h
  have hv : DifferentiableAt ℝ d.V z :=
    hu.diff.comp z (Interaction.graph_hasFDerivAt hr.diff).differentiableAt
  have hd := (ha _ hu.admissible).differentiableAt (by simp)
  unfold Commuted.D
  rw [fderiv_comp z hd hv, ContinuousLinearMap.comp_apply, Input.V,
    (hr.state hu).1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [next, Input.W, Function.comp_apply, map_smul, smul_eq_mul]
  ring

/-- Order zero is bounded. Every positive order carries a factor η. -/
structure Coeff (d : Input K N B) (n : ℕ) (a : State → ℝ) (C : ℝ) : Prop where
  jet : Jet n d.q (a ∘ d.V) C
  positive : ∀ m, 1 ≤ m → m ≤ n → |T m (a ∘ d.V) d.q| ≤ C * d.η

variable {d : Input K N B} {a : State → ℝ}

theorem Coeff.mono (h : Coeff d n a C) (hc : C ≤ H) : Coeff d n a H :=
  ⟨h.jet.mono hc, fun m hp hm => (h.positive m hp hm).trans
    (mul_le_mul_of_nonneg_right hc d.nonneg)⟩

theorem Coeff.restrict (h : Coeff d n a C) (hm : m ≤ n) : Coeff d m a C :=
  ⟨⟨h.jet.smooth,fun k hk => h.jet.bound k (hk.trans hm)⟩,
    fun k hp hk => h.positive k hp (hk.trans hm)⟩

theorem finite_coeff {α : Type*} [Fintype α] {a : α → State → ℝ}
    (h : ∀ j, ∃ C, 0 ≤ C ∧ ∀ d : Input K N B, Coeff d n (a j) C) :
    ∃ C, 0 ≤ C ∧ ∀ (d : Input K N B) j, Coeff d n (a j) C := by
  choose c hc hcoeff using h
  refine ⟨∑ j, c j, Finset.sum_nonneg (fun j _ => hc j), fun d j => ?_⟩
  exact (hcoeff j d).mono (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ j))

private theorem base_coeff (hK : IsCompact K) (ho : K ⊆ oblique)
    (ha : SmoothState a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, |a u| ≤ C := by
  obtain ⟨C,h⟩ := hK.exists_bound_of_continuousOn
    (f := a) (fun u hu => (ha u (ho hu)).continuousAt.continuousWithinAt)
  refine ⟨|C|, abs_nonneg _, fun u hu => ?_⟩
  exact (Real.norm_eq_abs _ ▸ h u hu : |a u| ≤ C).trans (le_abs_self _)

/-- The number of derivatives on W is one less than the order
on a(U). Compactness is used only for the undifferentiated state. -/
theorem coefficient (hK : IsCompact K) (ho : K ⊆ oblique)
    (hB : 0 ≤ B) (hn : n ≤ N+1) (ha : SmoothState a) :
    ∃ C, 0 ≤ C ∧ ∀ d : Input K N B, Coeff d n a C := by
  induction n generalizing a with
  | zero =>
    obtain ⟨C,hc,hC⟩ := base_coeff hK ho ha
    refine ⟨C,hc,fun d => ⟨⟨(ha _ (ho d.state)).comp _ d.V_smooth,?_⟩,?_⟩⟩
    · intro m hm
      rw [Nat.eq_zero_of_le_zero hm, Commuted.T_zero]
      exact hC _ d.state
    · omega
  | succ n ih =>
    obtain ⟨C,hc,hC⟩ := base_coeff hK ho ha
    have hn' : n ≤ N := Nat.le_of_succ_le_succ hn
    obtain ⟨D,hd,hD⟩ := finite_coeff
      (a := fun t : Family × Family => next a t.1 t.2)
      (fun _ => ih (by omega) (ha.next _ _))
    let L : ℝ := Fintype.card Family * (2^n * (D*B))
    have hl : 0 ≤ L := by unfold L; positivity
    refine ⟨max C L, le_max_of_le_left hc, fun d => ?_⟩
    have ht : Jet n d.q (fun z => ∑ j, (next a d.i j ∘ d.V) z * d.W j z) (L*d.η) := by
      have h := Jet.sum (fun j => (hD d (d.i,j)).jet.mul (d.waves hB hn' j))
      exact h.mono (by unfold L; exact le_of_eq (by ring))
    have hi (m : ℕ) (hp : 1 ≤ m) (hm : m ≤ n+1) :
        |T m (a ∘ d.V) d.q| ≤ max C L * d.η := by
      cases m with
      | zero => omega
      | succ k =>
        rw [Commuted.T_succ', Commuted.T_congr k (differentiate d ha)]
        exact (ht.bound k (Nat.le_of_succ_le_succ hm)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) d.nonneg)
    refine ⟨⟨(ha _ (ho d.state)).comp _ d.V_smooth,?_⟩,hi⟩
    rintro (_|m) hm
    · exact (hC _ d.state).trans (le_max_left _ _)
    · exact (hi _ (Nat.succ_pos _) hm).trans
        (mul_le_of_le_one_right (le_max_of_le_left hc) d.eta_le)

/-- A finite list makes all coefficients uniform in the choice of
principal and transverse families, with the same constant at all points. -/
inductive Tag
  | speed (i j : Family)
  | gap (i j : Family)
  | linear (i j k : Family)
  | quadratic (j k l : Family)
  | coordinate (k : Slot)
  deriving Fintype

def Tag.fn : Tag → State → ℝ
  | .speed i j => fun u => speedDerivative i u j
  | .gap i j => fun u => eigenvalue j u - eigenvalue i u
  | .linear i j k => PlaneEquations.linear i j k
  | .quadratic j k l => PlaneEquations.quadratic j k l
  | .coordinate k => fun u => u k

theorem Tag.smooth (t : Tag) : SmoothState t.fn := by
  intro u hu
  cases t with
  | speed i j => exact speedDerivative_smooth i j hu
  | gap i j => exact (eigenvalue_smooth j hu).sub (eigenvalue_smooth i hu)
  | linear i j k => exact linear_smooth i j k hu
  | quadratic j k l => exact quadratic_smooth j k l hu
  | coordinate k => exact coord_smooth k u

theorem coefficients (hK : IsCompact K) (ho : K ⊆ oblique) (hB : 0 ≤ B) (N : ℕ) :
    ∃ C, B ≤ C ∧ ∀ (d : Input K N B) t, Coeff d (N+1) (Tag.fn t) C := by
  obtain ⟨C,_,hC⟩ := finite_coeff (K := K) (N := N) (n := N+1) (a := Tag.fn)
    (fun t => coefficient hK ho hB le_rfl t.smooth)
  exact ⟨max B C, le_max_left _ _, fun d t => (hC d t).mono (le_max_right _ _)⟩

namespace Input
variable (d : Input K N B)

def speed (j : Family) := (Tag.speed d.i j).fn ∘ d.V

def jSource (z : Point) :=
  d.speed d.i z * d.v z + d.J z * (∑ j, d.speed j z * d.W j z)

theorem j_equation : Commuted.D (1,0) d.J =ᶠ[𝓝 d.q] d.jSource := by
  filter_upwards [d.near] with z hz
  exact hz.1.spacing_eq hz.2

/-- The quadratic forcing also represents the equation of v, since the
weak wave in its own slot vanishes identically. -/
theorem v_equation :
    Commuted.D (1,0) d.v =ᶠ[𝓝 d.q] weakSource d.i d.i d.U d.X := by
  filter_upwards [d.near] with z hz
  unfold weakSource Commuted.forcing
  simp only [Function.comp_apply]
  rw [linear_eq d.i d.i _ (fun k => weak d.i d.U d.X k z),
    quadratic_eq d.i _ (fun k => weak d.i d.U d.X k z)]
  have hz0 : weak d.i d.U d.X d.i z = 0 := by rw [weak_self]
  rw [hz0,mul_zero,mul_zero,sub_zero,sub_zero]
  exact hz.1.amplitude_eq hz.2

end Input

/-- Positive orders give an extra factor ε for J and η for v. -/
structure Strong (d : Input K N B) (m : ℕ) (H : ℝ) : Prop where
  J : Jet m d.q d.J H
  v : Jet m d.q d.v (H*d.ε)
  Jpos : ∀ k, 1 ≤ k → k ≤ m → |T k d.J d.q| ≤ H * d.ε
  vpos : ∀ k, 1 ≤ k → k ≤ m → |T k d.v d.q| ≤ H * (d.ε*d.η)

theorem Strong.mono (h : Strong d m C) (hle : C ≤ H) : Strong d m H :=
  ⟨h.J.mono hle,h.v.mono (mul_le_mul_of_nonneg_right hle d.eps_nonneg),
    fun k h₁ h₂ => (h.Jpos k h₁ h₂).trans (mul_le_mul_of_nonneg_right hle d.eps_nonneg),
    fun k h₁ h₂ => (h.vpos k h₁ h₂).trans
      (mul_le_mul_of_nonneg_right hle (mul_nonneg d.eps_nonneg d.nonneg))⟩

theorem strong_zero (d : Input K N B) : Strong d 0 B := by
  refine ⟨⟨d.J_smooth,?_⟩,⟨d.v_smooth,?_⟩,?_,?_⟩
  · intro m hm
    rw [Nat.eq_zero_of_le_zero hm]
    exact d.J0
  · intro m hm
    rw [Nat.eq_zero_of_le_zero hm]
    exact d.v0
  · omega
  · omega

def jCost (n : ℕ) (H : ℝ) : ℝ :=
  2^n * (H*H) + 2^n * (H * (Fintype.card Family * (2^n * (H*H))))

/-- Only derivatives through order n occur in the right sides of both
equations. The spacing itself appears without a smallness factor. -/
theorem source_bounds (hB : 0 ≤ B) (hH : B ≤ H) (hn : n ≤ N)
    (hs : Strong d n H) (hc : ∀ t, Coeff d n (Tag.fn t) H) :
    Jet n d.q d.jSource (jCost n H * d.ε) ∧
    Jet n d.q (weakSource d.i d.i d.U d.X)
      (Commuted.forcingCost n (Fintype.card Family) H * (d.ε * d.η)) := by
  have hw (j : Family) : Jet n d.q (d.W j) (H*d.η) :=
    (d.waves hB hn j).mono (mul_le_mul_of_nonneg_right hH d.nonneg)
  have hη := d.small
  have hnon := hB.trans hH
  constructor
  · have he (j : Family) := (hw j).mono (mul_le_mul_of_nonneg_left hη hnon)
    have hg (j : Family) : Jet n d.q (d.speed j) H := (hc (.speed d.i j)).jet
    have hh := ((hg d.i).mul hs.v).add (hs.J.mul
      (Jet.sum (fun j => (hg j).mul (he j))))
    exact hh.mono (by unfold jCost; exact le_of_eq (by ring))
  · exact Commuted.forcing_bound hnon d.nonneg d.small hs.v hs.J
      (fun k => (hc (.linear d.i d.i k)).jet)
      (fun k l => (hc (.quadratic d.i k l)).jet) hw

theorem strong_next (hB : 0 ≤ B) (hC : B ≤ C) (hn : n ≤ N)
    (hs : Strong d n C) (hc : ∀ t, Coeff d n (Tag.fn t) C)
    (hH : C ≤ H) (hJ : jCost n C ≤ H)
    (hv : Commuted.forcingCost n (Fintype.card Family) C ≤ H) :
    Strong d (n+1) H := by
  obtain ⟨hj,hv'⟩ := source_bounds hB hC hn hs hc
  have jpos (k : ℕ) (hp : 1 ≤ k) (hk : k ≤ n+1) :
      |T k d.J d.q| ≤ H * d.ε := by
    cases k with
    | zero => omega
    | succ l =>
      rw [Commuted.T_succ', Commuted.T_congr l d.j_equation]
      exact (hj.bound l (Nat.le_of_succ_le_succ hk)).trans
        (mul_le_mul_of_nonneg_right hJ d.eps_nonneg)
  have vpos (k : ℕ) (hp : 1 ≤ k) (hk : k ≤ n+1) :
      |T k d.v d.q| ≤ H * (d.ε * d.η) := by
    cases k with
    | zero => omega
    | succ l =>
      rw [Commuted.T_succ', Commuted.T_congr l d.v_equation]
      exact (hv'.bound l (Nat.le_of_succ_le_succ hk)).trans
        (mul_le_mul_of_nonneg_right hv (mul_nonneg d.eps_nonneg d.nonneg))
  have h₀ := hB.trans (hC.trans hH)
  refine ⟨⟨d.J_smooth,?_⟩,⟨d.v_smooth,?_⟩,jpos,vpos⟩
  · rintro (_|k) hk
    · exact d.J0.trans (hC.trans hH)
    · exact (jpos _ (Nat.succ_pos _) hk).trans (mul_le_of_le_one_right h₀ d.upper)
  · rintro (_|k) hk
    · exact d.v0.trans (mul_le_mul_of_nonneg_right (hC.trans hH) d.eps_nonneg)
    · exact (vpos _ (Nat.succ_pos _) hk).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right d.eps_nonneg d.eta_le) h₀)

theorem strong (hB : 0 ≤ B) (hC : B ≤ C)
    (hc : ∀ (d : Input K N B) t, Coeff d (N+1) (Tag.fn t) C) (hn : n ≤ N+1) :
    ∃ H, C ≤ H ∧ ∀ d : Input K N B, Strong d n H := by
  induction n with
  | zero => exact ⟨C,le_rfl,fun d => (strong_zero d).mono hC⟩
  | succ n ih =>
    obtain ⟨H,hH,hs⟩ := ih (by omega)
    let M := max H (max (jCost n H) (Commuted.forcingCost n (Fintype.card Family) H))
    refine ⟨M,hH.trans (le_max_left _ _),fun d => ?_⟩
    exact strong_next hB (hC.trans hH) (Nat.le_of_succ_le_succ hn) (hs d)
      (fun t => ((hc d t).restrict (by omega)).mono hH) (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))

/-- A single constant for the strong variables, all coefficient arrays
and all state coordinates, including their positive orders through N+1. -/
structure Pure (d : Input K N B) (H : ℝ) : Prop where
  strong : Strong d (N+1) H
  coeff : ∀ t, Coeff d (N+1) (Tag.fn t) H

theorem uniform (hK : IsCompact K) (ho : K ⊆ oblique) (hB : 0 ≤ B) (N : ℕ) :
    ∃ H, B ≤ H ∧ ∀ d : Input K N B, Pure d H := by
  obtain ⟨C,hC,hc⟩ := coefficients hK ho hB N
  obtain ⟨H,hH,hs⟩ := strong hB hC hc le_rfl
  exact ⟨H,hC.trans hH,fun d => ⟨hs d,fun t => (hc d t).mono hH⟩⟩

/-- The three powers in `ip:pure`. Each state coordinate is tested
with the same constant. -/
theorem Pure.orders (h : Pure d H) (hm : 1 ≤ m) (hn : m ≤ N+1) :
    (∀ l : Slot, |T m (fun z => d.V z l) d.q| ≤ H * d.η) ∧
    |T m d.J d.q| ≤ H * d.ε ∧ |T m d.v d.q| ≤ H * (d.ε * d.η) :=
  ⟨fun l => (h.coeff (.coordinate l)).positive _ hm hn,
   h.strong.Jpos _ hm hn, h.strong.vpos _ hm hn⟩

/-- Supply the commutation lemma with all of its quantitative inputs. -/
theorem Pure.strip (h : Pure d H) (hB : 0 ≤ B) (hH : B ≤ H)
    (j : Family) (hj : j ≠ d.i) :
    Commuted.StripAt N H d.ε d.η d.v d.J (gap d.i j d.U d.X)
      (fun k => linear d.i j k ∘ d.V) (fun k l => quadratic j k l ∘ d.V) d.W j d.q := by
  have hc (t : Tag) := (h.coeff t).restrict (Nat.le_succ N)
  exact ⟨d.ray.transport d.sol hj d.smoothU d.smoothX,
    ⟨d.v_smooth,fun m hm => h.strong.v.bound m (Nat.le_succ_of_le hm)⟩,
    d.J0.trans hH,
    fun m hm hn => h.strong.Jpos m hm (Nat.le_succ_of_le hn),
    (hc (.gap d.i j)).positive,
    fun k => (hc (.linear d.i j k)).jet,
    fun k l => (hc (.quadratic j k l)).jet,
    fun k => (d.waves hB le_rfl k).mono (mul_le_mul_of_nonneg_right hH d.nonneg)⟩

end
end MHDFourCusp.PureTime

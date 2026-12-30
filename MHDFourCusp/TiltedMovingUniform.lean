import MHDFourCusp.TiltedMovingTrace
import MHDFourCusp.TiltedMovingTaylor
import MHDFourCusp.TiltedMovingJets

/-!
# Two-sided physical profile with uniform amplitude and radius

All constants in the trace error are selected before the perturbation
and the trial. The limiting inverse is constructed by monotonicity on
an explicit closed subinterval, without extending a physical chart
through its singular label.
-/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8300
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Cusp.SimpleWave Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart Args)
open Collar (fixedEigen)
open CubeTrace (integrate_bound position_bound state_bound terminal_labels scaled_remainder
  traceCost signedRealCubeRoot)
open scoped ContDiff

private theorem physical_eigen_bounds (i : Family) (M : ℝ) :
    ∃ L H : ℝ, 0 ≤ L ∧ 0 < H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ a b : Args, dist a (MHD.rest,0) ≤ ε^5+M*ε → dist b (MHD.rest,0) ≤ ε^5+M*ε →
        ‖(fixedEigen i).vector b‖ ≤ H ∧
        ‖(fixedEigen i).vector a - (fixedEigen i).vector b‖ ≤ L * dist a b := by
  let f := (fixedEigen i).vector
  let o : Args := (MHD.rest,0)
  have reg : ContDiffAt ℝ ∞ f o :=
    (Terminal.fixedSelection i).branch.smooth.self_of_nhds.2.1
  obtain ⟨L,S,hS,lip⟩ := (reg.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨δ,hδ,ball⟩ := Metric.eventually_nhds_iff.mp ((eventually_mem_set.mpr hS).and
    (reg.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)))
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, ε^5 + M*ε < δ :=
    (show ContinuousAt (fun x : ℝ => x^5+M*x) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using hδ)
  refine ⟨L,‖f o‖+1,L.coe_nonneg,by positivity,?_⟩
  filter_upwards [fee.filter_mono nhdsWithin_le_nhds] with ε room
  intro a b ha hb
  refine ⟨(ball (hb.trans_lt room)).2.le,?_⟩
  rw [← dist_eq_norm]
  exact lip.dist_le_mul _ (ball (ha.trans_lt room)).1 _ (ball (hb.trans_lt room)).1

variable {a b : Strip.Point 2} {P : Problem 2 State} {u : Development P}
  {q₀ : Chart} {t₀ ε T B k r c C M H L : ℝ} {i : Family} {g : Icc a b → ℝ} {w : Budget}
  {G X A : Icc a b → ℝ} {R : Icc a b → State} {Z Z₁ Z₂ Z₃ : Icc a b → Q}

/-- Along the limiting normal line the eigenvector and spacing vary
with the same physical arguments. The two factors ε come from
different slots of the normalized state. -/
private theorem column_variation (he : 0 < ε) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (eig : ∀ a b : Args, dist a (MHD.rest,0) ≤ ε^5+M*ε → dist b (MHD.rest,0) ≤ ε^5+M*ε →
        ‖(fixedEigen i).vector b‖ ≤ H ∧
        ‖(fixedEigen i).vector a - (fixedEigen i).vector b‖ ≤ L * dist a b)
    {y : Icc a b} (zero : (Z y).2.1.1 = 0)
    (close : ∀ z, dist (pressureArgs (Z z)) (MHD.rest,0) ≤ ε^5+M*ε)
    (res : ∀ z, ‖(Z z).2.2.1‖ ≤ B*ε)
    (col : ∀ z, (Z₁ z).1 = ε • (fixedEigen i).vector (pressureArgs (Z z)) +
      (Z z).2.1.1 • (Z z).2.2.1)
    (bound : ∀ z, ‖Z₁ z‖ ≤ B)
    (hd : ∀ x ∈ Icc (-r) r, HasDerivAt (Z ∘ line y) (Z₁ (line y x)) x) :
    ‖(Z₁ y).1‖ ≤ H*ε ∧
    ∀ x ∈ Icc (-r) r, ‖(Z₁ (line y x)).1 - (Z₁ y).1‖ ≤ (L*B+B*B)*ε*|x| := by
  have contact : (Z₁ y).1 = ε • (fixedEigen i).vector (pressureArgs (Z y)) := by
    rw [col,zero,zero_smul,add_zero]
  constructor
  · rw [contact,norm_smul,Real.norm_eq_abs,abs_of_pos he,mul_comm]
    exact mul_le_mul_of_nonneg_right (eig _ _ (close y) (close y)).1 he.le
  intro x hx
  let z := line y x
  have drift : ‖Z z - Z y‖ ≤ B*|x| := by
    have d (a) (ha : a ∈ Icc (-r) r) : HasDerivAt (fun t => Z (line y t)-Z y)
        (Z₁ (line y a)) a := (hd a ha).sub_const _
    simpa only [z,Nat.zero_add,pow_one] using integrate_bound 0 hB (by simp) d
      (fun a _ => by simpa only [pow_zero,mul_one] using bound (line y a)) x hx
  have sp : |(Z z).2.1.1| ≤ B*|x| := by
    let v := Z z - Z y
    have eq : v.2.1.1 = (Z z).2.1.1 := by change (Z z).2.1.1 - _ = _; rw [zero,sub_zero]
    rw [← eq,← Real.norm_eq_abs]
    exact (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans drift))
  have arg := pressureArgs_dist (Z z) (Z y)
  rw [dist_eq_norm (Z z)] at arg
  have delta := (eig _ _ (close z) (close y)).2.trans
    (mul_le_mul_of_nonneg_left (arg.trans drift) hL)
  rw [contact,col,add_sub_right_comm,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he]
  exact (add_le_add (mul_le_mul_of_nonneg_left delta he.le)
    (mul_le_mul sp (res z) (norm_nonneg _) (by positivity))).trans_eq (by ring)

private theorem interval_span {y : Icc a b} (hr : 0 < r)
    (left : a 0 = -r) (right : b 0 = r) (h : |y.val 0| ≤ r/4) :
    Icc (-(r/2)) (r/2) ⊆ span y := by
  intro x hx
  obtain ⟨low,high⟩ := abs_le.mp h
  unfold span
  rw [left,right]
  exact ⟨by linarith only [hr,low,hx.1],by linarith only [hr,high,hx.2]⟩

private theorem signed_separation {z c : ℝ} (hc : 0 < c) :
    signedRealCubeRoot (z/c) = (c^((1:ℝ)/3))⁻¹ * signedRealCubeRoot z := by
  symm
  apply CubeTrace.root_unique
  rw [mul_pow,inv_pow,CubeTrace.cube,← Real.rpow_mul_natCast hc.le]
  norm_num
  rw [inv_mul_eq_div]

private theorem lower_column {q : Chart} {v : State} (he : 0 < ε)
    (hr : q.e = (fixedEigen i).scaled ε) (hg : q.e.ℓ v = 1) :
    ε ≤ ‖(fixedEigen i).ℓ‖ * ‖v‖ := by
  have h := q.e.ℓ.le_opNorm v
  rw [hg,norm_one,hr,Collar.fixed_row_norm i he,div_mul_eq_mul_div] at h
  simpa only [one_mul] using (le_div_iff₀ he).mp h

/-- The vertical trace of the actual solution. We use the left filter
to characterize the value, so no arbitrary value at the cusp enters. -/
def physicalTrace (u : Development P) (τ : ℝ) (θ : FullAtlas.Y 2) (x : ℝ) : State :=
  limUnder (𝓝[<] τ) (fun t => u.sol (FullAtlas.event t x θ))

/-- Terminal formula with an explicit two-sided interval, uniform
constant and the actual second label derivative of the spacing. -/
theorem Budget.trace_uniform (w : Budget) (i : Family) (hk : 0 < k) (M : ℝ) :
    ∃ K H : ℝ, 0 < K ∧ 0 < H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
        {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w)
        {r c C : ℝ} {m : ℝ → ℝ} {G X A : Icc a b → ℝ} {R : Icc a b → State}
        {Z : Icc a b → Q},
        0 < r → a 0 = -r → b 0 = r → Source u q₀ t₀ ε c k C a b →
        LastSpacing i ε 0 d.T (fun s (y : Icc a b) => d.q.J (d.F (atLabel s y))) m G →
        DomainTrace u d.q d.F d.T G X Z R A →
        q₀.e = (fixedEigen i).scaled ε →
        (∀ z : Icc a b, dist (q₀.args (atLabel t₀ z)) (MHD.rest,0) ≤ M*ε) →
        ∀ y, G y = 0 → (∀ z : Icc a b, (∀ j : Fin 2, z.val j.succ = y.val j.succ) → g z = 1) →
          let θ := fun j : Fin 2 => y.val j.succ
          let U := physicalTrace u (t₀+d.T) θ
          let β := deriv (deriv (G ∘ line y)) 0 / 6
          deriv (G ∘ line y) 0 = 0 ∧ k/6 ≤ β ∧ β ≤ (w.B₀+2)/6 ∧
          HasDerivAt (fun x => (Z (line y x)).1) (R y) 0 ∧
          ε ≤ ‖(fixedEigen i).ℓ‖ * ‖R y‖ ∧ ‖R y‖ ≤ H*ε ∧
          ∀ x, |x-X y| < k/6*(r/2)^3 →
            (∀ᶠ t in 𝓝[<] (t₀+d.T), FullAtlas.event t x θ ∈ u.dom) ∧
            Tendsto (fun t => u.sol (FullAtlas.event t x θ)) (𝓝[<] (t₀+d.T)) (𝓝 (U x)) ∧
            ‖U x - (Z y).1 -
              ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (x-X y)) • R y‖ ≤
                K*ε*|x-X y|^(2/3:ℝ) := by
  obtain ⟨L,H,hL,hH,eig⟩ := physical_eigen_bounds i M
  let B := w.B₀+2
  have hB : 0 < B := add_pos_of_nonneg_of_pos w.hB (by norm_num)
  let D := L*B+B*B
  have hD : 0 < D := by unfold D; positivity
  refine ⟨traceCost k B D H,H,by unfold traceCost; positivity,hH,?_⟩
  filter_upwards [self_mem_nhdsWithin,eig,w.last_derivatives i hk,w.normal_slices i hk]
    with ε he spectral jets slices
  change 0 < ε at he
  intro P u q₀ t₀ a b g d r c C m G X A R Z hr left right src last trace row init y zero unit θ U β
  obtain ⟨Z₁,Z₂,Z₃,bounds,derivs⟩ := jets d src last trace
  have hrow := d.row.trans row
  have inside := ((slices d hr left right src last y zero).1 0 ⟨le_rfl,d.pos⟩).inside
  let I := Icc (-(r/2)) (r/2)
  have sub : I ⊆ span y := interval_span hr left right inside
  have mid : I ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (neg_lt_zero.mpr (half_pos hr)) (half_pos hr)
  have central : (0:ℝ) ∈ I := mem_of_mem_nhds mid
  let spacing := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
  let fst := ContinuousLinearMap.fst ℝ State (Normal.Geometry (Fin 2) × Normal.State (Fin 2) State)
  let X₀ := X ∘ line y
  let J := G ∘ line y
  let J₁ := spacing ∘ Z₁ ∘ line y
  let J₂ := spacing ∘ Z₂ ∘ line y
  let J₃ := spacing ∘ Z₃ ∘ line y
  have de (x) (hx : x ∈ I) := derivs y x (sub hx)
  have dx (x) (hx : x ∈ I) : HasDerivAt X₀ (J x) x := (de x hx).1
  have dz (x) (hx : x ∈ I) : HasDerivAt (Z ∘ line y) (Z₁ (line y x)) x := (de x hx).2.1
  have dj (x) (hx : x ∈ I) : HasDerivAt J (J₁ x) x := by
    have eq : J = spacing ∘ Z ∘ line y := funext fun t => (trace.spacing (line y t)).symm
    rw [eq]
    exact spacing.hasFDerivAt.comp_hasDerivAt x (dz x hx)
  have d₁ (x) (hx : x ∈ I) : HasDerivAt J₁ (J₂ x) x :=
    spacing.hasFDerivAt.comp_hasDerivAt x (de x hx).2.2.1
  have d₂ (x) (hx : x ∈ I) : HasDerivAt J₂ (J₃ x) x :=
    spacing.hasFDerivAt.comp_hasDerivAt x (de x hx).2.2.2
  have h₀ : J 0 = 0 := by simp [J,zero]
  have h₁ : J₁ 0 = 0 :=
    TerminalTrace.stationary mid dj h₀ (fun x _ => last.nonneg (line y x))
  have hβ : β = J₂ 0/6 := by
    have h : deriv J =ᶠ[𝓝 0] J₁ := eventually_of_mem mid fun x hx => (dj x hx).deriv
    exact congrArg (fun t : ℝ => t/6) (h.deriv_eq.trans (d₁ 0 central).deriv)
  have spacing_bound (v : Q) : |spacing v| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v))
  have low (x) : k ≤ J₂ x := (bounds (line y x)).2.2.2.1
  have high (x) : J₂ x ≤ B := (le_abs_self _).trans
    ((spacing_bound _).trans (bounds (line y x)).2.1)
  have hβ₁ : k/6 ≤ β := by rw [hβ]; exact div_le_div_of_nonneg_right (low 0) (by norm_num)
  have hβ₂ : β ≤ B/6 := by rw [hβ]; exact div_le_div_of_nonneg_right (high 0) (by norm_num)
  have close (z) : dist (pressureArgs (Z z)) (MHD.rest,0) ≤ ε^5+M*ε :=
    (dist_triangle _ (q₀.args (atLabel t₀ z)) _).trans
      (add_le_add (bounds z).2.2.2.2.2.1 (init z))
  have res (z) : ‖(Z z).2.2.1‖ ≤ B*ε :=
    (bounds z).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right
      (show w.B₀+1 ≤ B by unfold B; linarith) he.le)
  have col (z) : (Z₁ z).1 = ε • (fixedEigen i).vector (pressureArgs (Z z)) +
      (Z z).2.1.1 • (Z z).2.2.1 := by
    rw [trace.spacing,(bounds z).2.2.2.2.2.2,hrow]
    rfl
  obtain ⟨size,diff⟩ := column_variation he hB.le hL spectral ((trace.spacing y).trans zero)
    close res col (fun z => (bounds z).1) dz
  have pol : (Z₁ y).1 = R y := by
    rw [(bounds y).2.2.2.2.2.2,zero,zero_smul,add_zero]
    exact (trace.contact y zero).2.1.symm
  have curve (x) (hx : x ∈ I) : k/2*x^2 ≤ J x := by
    have v := fiber_taylor (f := J) (g := J₁) (k := J₂) (c := k) (C := B) central hx
      (fun t ht => ⟨dj t ht,d₁ t ht,low t,high t⟩)
    simpa only [h₀,h₁,sub_zero,zero_mul,zero_add] using v.1
  obtain ⟨strict,gap,roots⟩ := terminal_labels (half_pos hr) hk dx curve
  have px := position_bound hB.le h₀ h₁ dx dj d₁ d₂
    (fun x _ => (spacing_bound _).trans (bounds (line y x)).2.2.1)
  have du (x) (hx : x ∈ I) : HasDerivAt (fun x => (Z (line y x)).1) (Z₁ (line y x)).1 x :=
    fst.hasFDerivAt.comp_hasDerivAt x (dz x hx)
  have pe := state_bound (Z₁ := fun x => (Z₁ (line y x)).1) (mul_nonneg hD.le he.le) du
    (fun x hx => by simpa only [line_zero] using diff x hx)
  rw [pol] at size
  refine ⟨(dj 0 central).deriv.trans h₁,hβ₁,hβ₂,?_,
    lower_column he hrow (trace.contact y zero).1.2.1,size,?_⟩
  · simpa only [line_zero,pol] using du 0 central
  intro x hx
  have origin : X₀ 0 = X y := by simp [X₀]
  obtain ⟨l,hl,eq⟩ := roots x (by rwa [origin])
  have mem := Ioo_subset_Icc_self hl
  have stamp (s) (z : Icc a b) (hz : ∀ j : Fin 2, z.val j.succ = y.val j.succ) :
      d.F (atLabel s z) = atLabel (t₀+s) z := by
    rw [d.clock,unit z hz,mul_one]
  have vertical := trace.vertical d.pos (fun s hs z => (d.data s hs z).1)
    stamp sub strict (Icc_mem_nhds hl.1 hl.2)
  change X₀ l = x at eq
  have ray : (∀ᶠ t in 𝓝[<] (t₀+d.T), FullAtlas.event t x θ ∈ u.dom) ∧
      Tendsto (fun t => u.sol (FullAtlas.event t x θ)) (𝓝[<] (t₀+d.T)) (𝓝 (Z (line y l)).1) := by
    rw [← eq]
    exact vertical
  have val : U x = (Z (line y l)).1 := ray.2.limUnder_eq
  rw [val]
  refine ⟨ray.1,ray.2,?_⟩
  have pos := px l mem
  rw [origin,eq,← hβ] at pos
  have lower := gap l mem
  rw [origin,eq] at lower
  have stateR := pe l mem
  simp only [line_zero,pol] at stateR
  rw [← signed_separation ((div_pos hk (by norm_num : (0:ℝ) < 6)).trans_le hβ₁)]
  exact scaled_remainder he hk hB.le hD.le hH.le hβ₁ size lower pos stateR

#print axioms Budget.trace_uniform
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

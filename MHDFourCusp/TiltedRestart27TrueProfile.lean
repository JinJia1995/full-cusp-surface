import MHDFourCusp.TiltedRestart27Endpoint
import MHDFourCusp.TiltedRestart27CoreModulus
import MHDFourCusp.TiltedMovingParameters

/-!
# One-sided physical traces with the true pressure coefficients

The β and packed value used here are the same limits as in the
smooth incoming chart. Moving either the angle or the contact time
between the trace theorem and the pole calculation is unnecessary.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber (pressureArgs physicalTrace coreWidth_le)
open FullAtlas (event)
open CubeTrace (signedRealCubeRoot)

theorem trace_parameters (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ A H K : ℝ, 0 < A ∧ 0 < H ∧ 0 < K ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {l h : Strip.Point 2} {t₀ κ r c B : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (p : CenteredPencil u q₀ t₀ i ε κ b l h T Y),
      0 < t₀ → 0 < r → l 0 = -r → h 0 = r →
      (∀ j : Fin 2, l j.succ = 0) → (∀ j : Fin 2, h j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k B l h → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc l h, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z, let Z := p.terminalState z
           let β := p.betaStar z
           let R := p.FStar z
           let τ := t₀+T z
           let x := label (Y z)
           β ∈ Icc (k/6) ((b.B₀+2)/6) ∧
           (‖Z‖ ≤ b.B₀+2 ∧ Z.2.1.1 = 0 ∧
             dist (pressureArgs Z) (MHD.rest,0) ≤ ε^5+M*ε ∧ ‖Z.2.2.1‖ ≤ (b.B₀+1)*ε ∧
             ((fixedEigen i).scaled ε).ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
           ∀ y, |y-x| < coreWidth i k b.Δ*ε^6 →
             (∀ s ∈ Ico t₀ τ, ∀ t ∈ Ico t₀ τ,
               ‖u.sol (event s y z)-u.sol (event t y z)‖^3 ≤ K*|s-t|) ∧
             Tendsto (fun t => u.sol (event t y z)) (𝓝[<] τ) (𝓝 (physicalTrace u τ z y)) ∧
             ‖physicalTrace u τ z y-Z.1-
                ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (y-x)) • R‖ ≤
               A*ε*|y-x|^(2/3:ℝ) := by
  obtain ⟨A,H,hA,hH,profile⟩ := b.columns_packed i hk M
  obtain ⟨K,hK,modulus⟩ := b.core_modulus i hk M
  refine ⟨A,H,K,hA,hH,hK,?_⟩
  filter_upwards [profile,modulus,b.identify i hk] with ε read price named
  intro ξ u q₀ l h t₀ κ r c B T Y p start hr left right lo up src row init z Z β R τ x
  obtain ⟨_,low,high,v,norm,zero,close,error,matchV,bounds,_,all⟩ :=
    read p (fun _ => rfl) hr left right src row init z
  obtain ⟨P,V,U,D,tr⟩ := (p.sheet z).dynamics.cusp
  have lim := (p.trial_trace z tr).packed.tendsto_at (p.center z)
  rw [p.trial_time] at lim
  have fixed : v = Z := (tendsto_nhds_unique matchV lim).trans
    (p.terminal_matches start z (p.phase z) (p.trial_trace z tr)).2.1.symm
  subst v
  obtain ⟨cubic,normal⟩ := named p start hr left right lo up src z
  have ray : R = ε • (fixedEigen i).vector (pressureArgs Z) := by
    rw [row] at normal
    exact normal
  rw [row] at bounds
  refine ⟨?_,⟨norm,zero,close,error,?_⟩,?_⟩
  · unfold β
    rw [cubic]
    exact ⟨low,high⟩
  · rw [ray]
    exact bounds
  intro y hy
  obtain ⟨_,trace,estimate⟩ := all y
    (hy.trans_le (mul_le_mul_of_nonneg_right (coreWidth_le i hk b.hΔ) (by positivity)))
  refine ⟨?_,trace,?_⟩
  · intro s hs t ht
    simpa only [sub_self,abs_zero,add_zero] using
      price p start hr left right src row init z s hs t ht y hy y hy
  unfold β
  rw [cubic,ray]
  exact estimate

theorem signed_profile_limit (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∃ A H K : ℝ, 0 < A ∧ 0 < H ∧ 0 < K ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {P₀ : Problem 2 State} {v : Development P₀} {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c A₀ : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ : ℝ} {T : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c j) k (A₀ j) (l j) (u j) ∧ (q j).e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε)) →
      ∀ (z : Angles) (x β : ℝ) (Z : Q) (R : State),
      t₀ < T z →
      Tendsto (fun j => t₀+S j z) along (𝓝 (T z)) →
      Tendsto (fun j => label (Y j z)) along (𝓝 x) →
      Tendsto (fun j => (h j).betaStar z) along (𝓝 β) →
      Tendsto (fun j => (h j).terminalState z) along (𝓝 Z) →
      Tendsto (fun j => (h j).FStar z) along (𝓝 R) →
      (∀ y, |y-x| ≤ coreWidth i k b.Δ*ε^6/64 → ∀ t ∈ Ioo t₀ (T z),
        Tendsto (fun j => (d j).sol (event t y z)) along (𝓝 (v.sol (event t y z)))) →
      let e := (fixedEigen i).scaled ε
      let w := coreWidth i k b.Δ*ε^6
      β ∈ Icc (k/6) ((b.B₀+2)/6) ∧
      ‖Z‖ ≤ b.B₀+2 ∧ ‖Z.2.2.1‖ ≤ (b.B₀+1)*ε ∧
      (e.ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
      ∀ y, |y-x| ≤ w/64 →
        Tendsto (fun j => physicalTrace (d j) (t₀+S j z) z y)
          along (𝓝 (physicalTrace v (T z) z y)) ∧
        Tendsto (fun t => v.sol (event t y z)) (𝓝[<] (T z)) (𝓝 (physicalTrace v (T z) z y)) ∧
        (∀ t ∈ Ioo t₀ (T z), ‖v.sol (event t y z)-physicalTrace v (T z) z y‖^3 ≤ K*|t-T z|) ∧
        ‖physicalTrace v (T z) z y - Z.1 -
          ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (y-x)) • R‖ ≤ A*ε*|y-x|^(2/3:ℝ) := by
  obtain ⟨A,H,K,hA,hH,hK,read⟩ := trace_parameters b i hk M
  refine ⟨A,H,K,hA,hH,hK,?_⟩
  filter_upwards [read,self_mem_nhdsWithin] with ε columns he
  change 0 < ε at he
  intro P₀ v ξ d q l u ρ κ c A₀ S Y t₀ T h start src z x β Z R late time pos cb lf lv current e w
  have facts (j) := columns (h j) start (src j).1 (src j).2.1 (src j).2.2.1
    (src j).2.2.2.1 (src j).2.2.2.2.1 (src j).2.2.2.2.2.1 (src j).2.2.2.2.2.2.1
    (src j).2.2.2.2.2.2.2 z
  have hβ : β ∈ Icc (k/6) ((b.B₀+2)/6) :=
    isClosed_Icc.mem_of_tendsto cb (Eventually.of_forall fun j => (facts j).1)
  have size := le_of_tendsto lf.norm (Eventually.of_forall fun j => (facts j).2.1.1)
  have res := le_of_tendsto lf.snd_nhds.snd_nhds.fst_nhds.norm
    (Eventually.of_forall fun j => (facts j).2.1.2.2.2.1)
  have norm (j) := (facts j).2.1.2.2.2.2
  refine ⟨hβ,size,res,⟨tendsto_nhds_unique ((e.ℓ.continuous.tendsto _).comp lv)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (norm j).1.symm)),
    ge_of_tendsto (lv.norm.const_mul ‖(fixedEigen i).ℓ‖)
      (Eventually.of_forall fun j => (norm j).2.1),
    le_of_tendsto lv.norm (Eventually.of_forall fun j => (norm j).2.2)⟩,?_⟩
  intro y hy
  have hw : 0 < w := mul_pos (coreWidth_pos i hk b.hΔ) (pow_pos he 6)
  have near := (pos.const_sub y).abs.eventually
    (gt_mem_nhds (show |y-x| < w by linarith only [hy,hw]))
  obtain ⟨limit,trace,rate⟩ := trace_inequality
    (U := fun j => physicalTrace (d j) (t₀+S j z) z y) (K := K)
    (u := fun t => v.sol (event t y z)) (f := fun j t => (d j).sol (event t y z))
    late time (near.mono fun j hj =>
      ⟨((facts j).2.2 y hj).1,((facts j).2.2 y hj).2.1⟩) (current y hy)
  exact ⟨limit,trace,rate,profile_limit ((div_pos hk (by norm_num)).trans_le hβ.1)
    limit lf.fst_nhds lv pos cb (near.mono fun j hj => ((facts j).2.2 y hj).2.2)⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.trace_parameters
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.signed_profile_limit

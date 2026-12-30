import MHDFourCusp.GeneralRoof

/-!
# A uniform margin for the actual endpoints

The angularly constant expansion through the order-one displacement
suffices. Only the leading slope test is imposed. We retain the signed
longitude order, even when two times coincide.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7600
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Localization

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D : ℝ}

def Gap (W : ℝ) (t x : Family → ℝ) : Prop :=
  ∀ i j, i.index < j.index → 2*|t i-t j|+4*W < x j-x i

theorem Gap.pair {W : ℝ} {t x : Family → ℝ} (gap : Gap W t x) (i j : Family) (ne : i ≠ j) :
    2*|t i-t j|+4*W < |x i-x j| := by
  have neq : i.index ≠ j.index := fun e => ne (Family.index_injective e)
  rcases lt_or_gt_of_ne neq with lt|gt
  · rw [abs_sub_comm (x i)]
    exact (gap i j lt).trans_le (le_abs_self _)
  rw [abs_sub_comm (t i)]
  exact (gap j i gt).trans_le (le_abs_self _)

theorem Gap.inj {W : ℝ} {t x : Family → ℝ} (gap : Gap W t x) (hw : 0 ≤ W) :
    Function.Injective x := by
  intro i j eq
  by_contra ne
  have bad := gap.pair i j ne
  rw [eq,sub_self,abs_zero] at bad
  exact (not_lt_of_ge (by positivity)) bad

theorem end_gap (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hs : ∀ p x, D < |x| → φ p x = 0) (W C : ℝ) :
    let d := fun p => timingData (hb p) (hm p)
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p (t x : Family → ℝ),
      (∀ i, |t i-(d p i).time ε| ≤ C*ε ∧ |x i-(d p i).position ε| ≤ C*ε) →
      Gap W t x := by
  intro d
  let T (i : Family) (z : ℝ × P) := (d z.2 i).τ + z.1*(d z.2 i).σ
  let X (i : Family) (z : ℝ × P) := (d z.2 i).c*T i z + z.1*(d z.2 i).ξ
  have cont := timing_continuous hb hc hs hm hf
  have ht (i) : Continuous (T i) := ((cont i).1.comp continuous_snd).add
    (continuous_fst.mul ((cont i).2.2.1.comp continuous_snd))
  have hx (i) : Continuous (X i) := (((cont i).2.1.comp continuous_snd).mul (ht i)).add
    (continuous_fst.mul ((cont i).2.2.2.1.comp continuous_snd))
  have margin : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j, i.index < j.index → ∀ p,
      2*|T i (ε,p)-T j (ε,p)| + ε*(4*W+6) < X j (ε,p)-X i (ε,p) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i.index < j.index
    · have near := uniform_lt
        ((continuous_const.mul ((ht i).sub (ht j)).abs).add (continuous_fst.mul continuous_const) :
          Continuous (fun z => 2*|T i z-T j z| + z.1*(4*W+6)))
        ((hx j).sub (hx i)) (fun p => by
          simp only [T,X,zero_mul,add_zero]
          exact location_order (hb p) (hm p) hij)
      exact near.mono fun _ ok _ => ok
    exact Eventually.of_forall fun _ h => (hij h).elim
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), C*ε < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num)
  filter_upwards [margin,small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with ε gap le he p t x close i j hij
  have pos : 0 < ε := he
  have time (i) : T i (ε,p) = ε*(d p i).time ε := by
    simp only [T,Profile.time,mul_add,mul_div_cancel₀ _ pos.ne']
  have place (i) : X i (ε,p) = ε*(d p i).position ε := by
    simp only [X,time,Profile.position]
    ring
  have main := gap i j hij p
  rw [place,place,time,time,← mul_sub,← mul_sub,abs_mul,abs_of_pos pos] at main
  have old : 2*|(d p i).time ε-(d p j).time ε|+4*W+6 <
      (d p j).position ε-(d p i).position ε := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [main]
  have aux := abs_sub_le (t i) ((d p i).time ε) (t j)
  have aux' := abs_sub_le ((d p i).time ε) ((d p j).time ε) (t j)
  rw [abs_sub_comm ((d p j).time ε) (t j)] at aux'
  linarith only [old,le,aux,aux',(close i).1,(close j).1,
    (abs_le.mp (close i).2).2,(abs_le.mp (close j).2).1]

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Gap.pair
#print axioms MHDFourCusp.MHD.General.Gap.inj
#print axioms MHDFourCusp.MHD.General.end_gap

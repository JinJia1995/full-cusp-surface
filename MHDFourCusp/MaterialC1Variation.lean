import MHDFourCusp.MaterialC1Motion
import MHDFourCusp.MaterialC1Tube

/-!
# An oscillation estimate on any closed material subarc

The tube radius is sent to zero before allowing endpoints to approach
the initial slice or the terminal point of a path. Only a bound on
the first jet along the closed path enters the limiting coefficient.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8100
noncomputable section
namespace MHDFourCusp.MHD.MaterialPath

open Cusp Cusp.FullBoundary Cusp.Cartesian Filter Set Topology
open Divergence Divergence.Average

variable {W : Set State} {g : Cauchy.Datum} {d : Development (Cauchy.problem W g)}
    {x : Space 2} {γ : ℝ → Space 2} {a b t r C Q ν : ℝ}

private theorem perturb {A B X Y : ℝ} (hX : |X-A| ≤ ν) (hY : |Y-B| ≤ ν)
    (hm : |Y-X| ≤ C) : |B-A| ≤ 2*ν+C := by
  rw [abs_le] at hX hY hm ⊢
  constructor <;> linarith

theorem Path.tube_variation (h : Path d x γ) (hw : W ⊆ Ω) (hC : 0 < C)
    (H : ∀ t ∈ Ioo 0 (time 2 x), ‖fderiv ℝ d.sol (γ t)‖ < C)
    (ha : 0 < a) (hab : a < b) (hb : b < time 2 x)
    (hQ : ∀ s ∈ Icc a b, |physicalDiv d (γ s)| ≤ Q) (hν : 0 < ν) :
    |physicalDiv d (γ b)-physicalDiv d (γ a)| ≤ 2*ν+fee*C*(Q+ν)*(b-a) := by
  let l := a/2
  let u := (b+time 2 x)/2
  have sub : Icc l u ⊆ Ioo 0 (time 2 x) := by
    intro s hs
    rcases hs with ⟨h₁,h₂⟩
    dsimp only [l,u] at *
    constructor <;> linarith
  have inside : Icc a b ⊆ Ioo l u := by
    rintro s ⟨h₁,h₂⟩
    constructor <;> dsimp only [l,u] <;> linarith
  have into : Icc a b ⊆ Icc l u := inside.trans Ioo_subset_Icc_self
  obtain ⟨r,hr,tube⟩ := h.tube hw H sub hν
  have localize (s) (hs : s ∈ Icc l u) (y) (hy : y ∈ K) :=
    tube s hs _ (Metric.mem_closedBall.mpr (sample_dist (γ s) hr.le hy))
  have reg (s) (hs : s ∈ Icc l u) (y) (hy : y ∈ K) :=
    (localize s hs y hy).1.1
  let M := fun s => moment (γ s) r d.sol
  let V := fun s => rate (γ s) r d.sol
  have deriv (s) (hs : s ∈ Icc a b) : HasDerivAt M (V s) s :=
    motion (fun t ht => h.ode t (sub ht)) reg (inside hs)
  have err (s) (hs : s ∈ Icc a b) : |M s-physicalDiv d (γ s)| ≤ ν := by
    rw [(h.at_center (sub (into hs))).2]
    exact moment_error hr (reg s (into hs)) fun y hy => (localize s (into hs) y hy).2
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope M V hab
    (fun s hs => (deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => deriv s (Ioo_subset_Icc_self hs))
  have hs' := into (Ioo_subset_Icc_self hs)
  have bound : |V s| ≤ fee*C*(Q+ν) := by
    refine rate_bound hr (reg s hs') (fun y hy => (localize s hs' y hy).1.2.1)
      (tube_speed hr hC (fun z hz => ⟨(tube s hs' z hz).1.1,(tube s hs' z hz).1.2.2⟩)) ?_
    intro y hy
    have center := hQ s (Ioo_subset_Icc_self hs)
    rw [(h.at_center (sub hs')).2] at center
    have diff := (localize s hs' y hy).2
    rw [abs_le] at center diff ⊢
    constructor <;> linarith
  rw [eq,abs_div,abs_of_pos (sub_pos.mpr hab),div_le_iff₀ (sub_pos.mpr hab)] at bound
  exact perturb (err a (left_mem_Icc.mpr hab.le)) (err b (right_mem_Icc.mpr hab.le)) bound

theorem Path.interior_variation (h : Path d x γ) (hw : W ⊆ Ω) (hC : 0 < C)
    (H : ∀ t ∈ Ioo 0 (time 2 x), ‖fderiv ℝ d.sol (γ t)‖ < C)
    (ha : 0 < a) (hab : a < b) (hb : b < time 2 x)
    (hQ : ∀ s ∈ Icc a b, |physicalDiv d (γ s)| ≤ Q) :
    |physicalDiv d (γ b)-physicalDiv d (γ a)| ≤ fee*C*Q*(b-a) := by
  let f := fun ν : ℝ => 2*ν+fee*C*(Q+ν)*(b-a)
  have hf : Continuous f := by unfold f; fun_prop
  have hx : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
  have hc : |physicalDiv d (γ b)-physicalDiv d (γ a)| ≤ f 0 :=
    ContinuousWithinAt.closure_le hx continuousWithinAt_const hf.continuousWithinAt
      (fun ν hν => h.tube_variation hw hC H ha hab hb hQ hν)
  simpa only [f,mul_zero,zero_add,add_zero] using hc

theorem Path.variation (h : Path d x γ) (hw : W ⊆ Ω) (hC : 0 < C)
    (H : ∀ t ∈ Ioo 0 (time 2 x), ‖fderiv ℝ d.sol (γ t)‖ < C)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ time 2 x)
    (hQ : ∀ s ∈ Icc a b, |physicalDiv d (γ s)| ≤ Q) :
    |physicalDiv d (γ b)-physicalDiv d (γ a)| ≤ fee*C*Q*(b-a) := by
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  let E := Ioo a c ×ˢ Ioo c b
  have edge : (a,b) ∈ closure E := by
    unfold E
    rw [closure_prod_eq,closure_Ioo hac.ne,closure_Ioo hcb.ne]
    exact ⟨left_mem_Icc.mpr hac.le,right_mem_Icc.mpr hcb.le⟩
  let q := physicalDiv d ∘ γ
  have cont : ContinuousOn q (Icc 0 (time 2 x)) := (physicalDiv_cont d).comp h.cont h.live
  have ca := cont a ⟨ha,hab.le.trans hb⟩
  have cb := cont b ⟨ha.trans hab.le,hb⟩
  have P : MapsTo Prod.fst E (Icc 0 (time 2 x)) := fun _ hz =>
    ⟨ha.trans hz.1.1.le,hz.1.2.le.trans (hcb.le.trans hb)⟩
  have R : MapsTo Prod.snd E (Icc 0 (time 2 x)) := fun _ hz =>
    ⟨(ha.trans hac.le).trans hz.2.1.le,hz.2.2.le.trans hb⟩
  have cf : ContinuousWithinAt (fun z : ℝ × ℝ => |q z.2-q z.1|) E (a,b) :=
    ((cb.comp (f := Prod.snd) (x := (a,b)) continuous_snd.continuousWithinAt R).sub
      (ca.comp (f := Prod.fst) (x := (a,b)) continuous_fst.continuousWithinAt P)).abs
  have cg : Continuous (fun z : ℝ × ℝ => fee*C*Q*(z.2-z.1)) := by fun_prop
  apply ContinuousWithinAt.closure_le edge cf cg.continuousWithinAt
  rintro ⟨s,t⟩ ⟨⟨hs,hsc⟩,⟨hct,ht⟩⟩
  exact h.interior_variation hw hC H (ha.trans_lt hs) (hsc.trans hct) (ht.trans_le hb)
    (fun z hz => hQ z ⟨hs.le.trans hz.1,hz.2.trans ht.le⟩)

end MHDFourCusp.MHD.MaterialPath
end
#print axioms MHDFourCusp.MHD.MaterialPath.Path.variation

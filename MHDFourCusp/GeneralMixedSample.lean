import MHDFourCusp.GeneralMixedAll

/-!
# Quantitative recovery at the pressure entrance with an explicit polynomial cost
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Mixed
open Cusp Set Filter Topology
open PressureEnergy (Point)
open PressureWord (step jet jet_cons step_smooth jet_add jet_linear jet_congr leibniz terms)
open scoped ContDiff
variable {S E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
open Divergence (Field)
variable {N q : ℕ} {K : Set State} {L ε : ℝ} {u v : Field} {x : Point}

structure Compared (N q : ℕ) (K : Set State) (L ε : ℝ) (u v : Field) (x : Point) : Prop where
  small : ε ∈ Ioc (0:ℝ) 1
  uk : u x ∈ K
  vk : v x ∈ K
  su : ContDiffAt ℝ ∞ u x
  sv : ContDiffAt ℝ ∞ v x
  eu : Evolution u x
  ev : Evolution v x
  reference : ∀ α : PressureWord.Word, α.length ≤ N → ‖jet α v x‖ ≤ L*(ε^(102*α.length))⁻¹
  close : ∀ α : PressureWord.Word, none ∉ α → α.length ≤ N →
    ‖jet α u x-jet α v x‖ ≤ ε^q

private structure Sample (N q : ℕ) (K : Set State) (L : ℝ) where
  ε : ℝ
  u : Field
  v : Field
  x : Point
  data : Compared N q K L ε u v x

theorem recover (N q : ℕ) (hL : 0 ≤ L) (hK : IsCompact K) (hc : Convex ℝ K) (ho : K ⊆ Ω) :
    ∃ C ≥ (0:ℝ), ∀ {ε u v x}, Compared N q K L ε u v x →
      ∀ α : PressureWord.Word, α.length ≤ N →
        ‖jet α u x-jet α v x‖ ≤ C*(ε^(102*α.length))⁻¹ * ε^q := by
  let Y := Sample N q K L
  let r : Scale Y := ⟨fun p => (p.ε^102)⁻¹,fun p => p.ε^q,
    fun p => inv_nonneg.mpr (pow_nonneg p.data.small.1.le _),
    fun p => pow_nonneg p.data.small.1.le _⟩
  have repr (p : Y) (n : ℕ) : (r.R p)^n = (p.ε^(102*n))⁻¹ := by
    change ((p.ε^102)⁻¹)^n = _
    rw [inv_pow,pow_mul]
  have all : ∀ m, Level r Sample.u Sample.v Sample.x N m := by
    refine mixed hK hc ho (fun p => p.data.uk) (fun p => p.data.vk)
      (fun p => p.data.su) (fun p => p.data.sv) (fun p => p.data.eu) (fun p => p.data.ev) ?_
    intro α ha hn
    refine ⟨1+L,by positivity,?_⟩
    intro p
    have hp := p.data.small.1
    have he := p.data.small.2
    have high := p.data.reference α hn
    have low := p.data.close α ha hn
    have one : 1 ≤ (r.R p)^α.length := by
      rw [repr]
      exact one_le_inv₀ (pow_pos hp _ ) |>.mpr (pow_le_one₀ hp.le he)
    rw [← repr] at high
    have aux : 1 ≤ (1+L)*(r.R p)^α.length :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hL) one
    refine ⟨?_,high.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans one)),?_⟩
    · rw [add_mul,one_mul]
      exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (add_le_add
        ((low.trans (pow_le_one₀ hp.le he)).trans one) high)
    exact low.trans (le_mul_of_one_le_left (r.positive p) aux)
  obtain ⟨C,hC,fee⟩ := uniform all
  refine ⟨C,hC,?_⟩
  intro ε u v x h α hn
  let p : Y := ⟨ε,u,v,x,h⟩
  rw [← show (r.R p)^α.length = (ε^(102*α.length))⁻¹ from repr p _]
  exact fee α hn p

theorem precise (N q : ℕ) (hL : 0 ≤ L) (hK : IsCompact K) (hc : Convex ℝ K) (ho : K ⊆ Ω) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {u v x}, Compared N (102*N+q+1) K L ε u v x →
      ∀ α : PressureWord.Word, α.length ≤ N → ‖jet α u x-jet α v x‖ ≤ ε^q := by
  obtain ⟨C,hC,pay⟩ := recover N (102*N+q+1) hL hK hc ho
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), C*ε < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simp)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds] with ε hsmall
  intro u v x h α ha
  obtain ⟨hp,he⟩ := h.small
  refine (pay h α ha).trans ?_
  have le := inv_anti₀ (pow_pos hp _) (pow_le_pow_of_le_one hp.le he
    (Nat.mul_le_mul_left 102 ha))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le hC)
    (pow_nonneg hp.le _)).trans ?_
  rw [pow_succ,pow_add,← mul_assoc,← mul_assoc,mul_assoc C,inv_mul_cancel₀ (pow_pos hp _).ne',
    mul_one,mul_right_comm]
  exact mul_le_of_le_one_left (pow_nonneg hp.le _) hsmall.le

end MHDFourCusp.MHD.CartesianEnergy.Mixed
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Mixed.recover
#print axioms MHDFourCusp.MHD.CartesianEnergy.Mixed.precise

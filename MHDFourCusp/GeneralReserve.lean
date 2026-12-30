import MHDFourCusp.GeneralEndpointControl

/-!
# A spacing reserve uniform on compact families

The coarse expansion retains the time left to the actual impact.
The sharper estimate on the last unit interval is only needed
inside the critical label band.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Endpoint
open Set Filter Topology Localization

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
  {d : P → Profile} {S : Set ℝ} {η L K D r : ℝ}

def reserveCost (u : Profile) (K D L : ℝ) :=
  let m := min 1 (u.k/2)
  let p := Profile.coarseCost K D L + u.k * (|u.σ|+1)
  max ((1+p/m)/u.k) (2/u.k)

omit [CompactSpace P] in
theorem reserve_cont (hk : Continuous fun p => (d p).k)
    (hσ : Continuous fun p => (d p).σ) (K D L : ℝ) :
    Continuous fun p => reserveCost (d p) K D L := by
  have hn (p) := (d p).k_pos.ne'
  have hm (p) : min 1 ((d p).k/2) ≠ 0 := (lt_min one_pos (half_pos (d p).k_pos)).ne'
  have hp := continuous_const (y := Profile.coarseCost K D L) |>.add
    (hk.mul (hσ.abs.add (continuous_const (y := (1:ℝ)))))
  exact ((continuous_const.add (hp.div ((continuous_const (y := (1:ℝ))).min (hk.div_const 2)) hm)).div hk hn).max
    (continuous_const.div hk hn)

variable {u : Profile} {ε s a J T W : ℝ}

theorem reserve_point (c : u.Control S η K) (hD : 0 ≤ D) (hL : 0 < L) (hr : 0 < r)
    (he : 0 < ε) (hs : ε ≤ 1) (hw : u.window K D L ≤ W)
    (fine : u.lowerCost η K D W*ε ≤ u.k/2)
    (outside : ε + ε*u.k + u.lowerCost η K D W * ε^2 ≤ η/2*r^2)
    (hS : a ∈ S) (hs₀ : 0 ≤ s) (ht : ε*s ≤ L) (hT : s < T) (h₁ : T < u.time ε + 1)
    (hJ : u.Spacing D ε s a J)
    (near : u.time ε - 1 < s → a ∈ Icc (u.a₀-r) (u.a₀+r) → u.k/2 * (ε*(T-s)) ≤ J) :
    ε*(T-s) ≤ reserveCost u K D L * J := by
  let m := min 1 (u.k/2)
  let Q := Profile.coarseCost K D L + u.k * (|u.σ|+1)
  have hk := u.k_pos
  have hm : 0 < m := lt_min one_pos (half_pos hk)
  have hQ : 0 ≤ Q := by
    have := c.bound
    unfold Q Profile.coarseCost
    positivity
  have rough (hj : m*ε ≤ J) : ε*(T-s) ≤ reserveCost u K D L * J := by
    have pos := (mul_pos hm he).le.trans hj
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_left ((1+Q/m)/u.k) (2/u.k)) pos)
    rw [div_mul_eq_mul_div,le_div_iff₀ hk]
    have hc := c.coarse hS hD he hs hs₀ ht hJ
    have h₀ := u.scaled_time he (rfl : T-u.time ε = T-u.time ε)
    have he' := mul_le_mul_of_nonneg_left
      (show u.σ + (T-u.time ε) ≤ |u.σ|+1 by linarith only [le_abs_self u.σ,h₁])
      (mul_pos he hk).le
    have fee : Q*ε ≤ Q/m*J := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hm]
      linarith only [mul_le_mul_of_nonneg_left hj hQ]
    unfold Q at fee ⊢
    linarith only [hc,fee,he',congrArg (· * u.k) h₀,u.normalized]
  by_cases far : s-u.time ε ≤ -u.window K D L
  · exact rough ((mul_le_of_le_one_left he.le (min_le_left _ _)).trans
      (c.far hS hD he hs hs₀ ht far hJ))
  have w : 1 ≤ W := (le_max_left _ _).trans hw
  have hv : |s-u.time ε| ≤ W :=
    abs_le.mpr ⟨by linarith only [far,hw],by linarith only [w,hT,h₁]⟩
  have low := c.lower hS he rfl hv hJ
  by_cases last : u.time ε-1 < s
  · by_cases inside : a ∈ Icc (u.a₀-r) (u.a₀+r)
    · have h := near last inside
      have pos := (mul_pos (half_pos hk) (mul_pos he (sub_pos.mpr hT))).le.trans h
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) pos)
      rw [div_mul_eq_mul_div,le_div_iff₀ hk]
      linarith only [h]
    apply rough
    have hd : r ≤ |a-u.a₀| := by
      by_contra! h
      rw [abs_lt] at h
      exact inside ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hd 2) (half_pos c.positive).le
    have hp := mul_le_mul_of_nonneg_left
      (show s-u.time ε ≤ 1 by linarith only [hT,h₁]) (mul_pos he hk).le
    have h₀ : m*ε ≤ ε := mul_le_of_le_one_left he.le (min_le_left _ _)
    linarith only [h₀,hl,hp,low,outside]
  apply rough
  have q := mul_nonneg (half_pos c.positive).le (sq_nonneg |a-u.a₀|)
  have hshift := mul_le_mul_of_nonneg_left
    (show s-u.time ε ≤ -1 by linarith only [last]) (mul_pos he hk).le
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) he.le).trans
    (by linarith only [low,q,hshift,mul_le_mul_of_nonneg_right fine he.le])

theorem reserve (ht : Continuous fun p => (d p).τ) (hσ : Continuous fun p => (d p).σ)
    (hk : Continuous fun p => (d p).k) (c : ∀ p, (d p).Control S η K)
    (hη : 0 < η) (hD : 0 ≤ D) (hL : 0 < L) (hr : 0 < r) :
    ∃ A > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p (s a J T : ℝ),
      let u := d p
      a ∈ S → 0 ≤ s → ε*s ≤ L → s < T → T < u.time ε + 1 → u.Spacing D ε s a J →
      0 ≤ J → (u.time ε - 1 < s → a ∈ Icc (u.a₀-r) (u.a₀+r) →
        u.k/2 * (ε*(T-s)) ≤ J) → ε*(T-s) ≤ A*J := by
  have hw : Continuous fun p => (d p).window K D L :=
    continuous_const.max (hσ.add (continuous_const.div hk (fun p => (d p).k_pos.ne')))
  obtain ⟨W,hW⟩ := (eventually_bound hw).exists
  obtain ⟨A,hA,fee⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_bound (reserve_cont hk hσ K D L))).exists
  have hl := (lower_cont ht hσ η K D W).comp (continuous_snd (X := ℝ))
  have first := uniform_lt (hl.mul continuous_fst) ((hk.div_const 2).comp continuous_snd)
    (fun p => by simpa using half_pos (d p).k_pos)
  have second := uniform_lt ((continuous_fst.add (continuous_fst.mul
    (hk.comp continuous_snd))).add (hl.mul (continuous_fst.pow 2)))
    (continuous_const (y := η/2*r^2)) (fun p => by
      simpa using mul_pos (half_pos hη) (sq_pos_of_ne_zero hr.ne'))
  refine ⟨A,hA,?_⟩
  filter_upwards [first,second,Ioo_mem_nhdsGT zero_lt_one] with ε h₁ h₂ he p s a J T u
    hS hs le hT top eq pos near
  exact (reserve_point (c p) hD hL hr he.1 he.2.le (hW p) (h₁ p).le (h₂ p).le
    hS hs le hT top eq near).trans (mul_le_mul_of_nonneg_right (fee p) pos)

end MHDFourCusp.MHD.General.Endpoint
end
#print axioms MHDFourCusp.MHD.General.Endpoint.reserve_point
#print axioms MHDFourCusp.MHD.General.Endpoint.reserve

import MHDFourCusp.GraphDomain

/-! Construct a common spacelike graph using only the incoming
physical bands and the pinch witnesses. No claim is made about points
of the boundary above this graph. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Cauchy
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary Set

def tentHeight (T X : SurfaceData) (i : Family) : Height :=
  fun x y => T i y - (17/32)*|x-X i y|

private def heightTerm (R₀ : ℝ → ℝ) (h : ℝ) (T X : SurfaceData)
    (x : ℝ) (y : Y 2) : Option Family → ℝ
  | none => R₀ x-h/4
  | some i => tentHeight T X i x y

def bandRoof (R₀ : ℝ → ℝ) (h : ℝ) (T X : SurfaceData) : Height :=
  fun x y => Finset.univ.sup' Finset.univ_nonempty (heightTerm R₀ h T X x y)

private theorem le_bandRoof (R₀ : ℝ → ℝ) (h : ℝ) (T X : SurfaceData)
    (x : ℝ) (y : Y 2) (j : Option Family) :
    heightTerm R₀ h T X x y j ≤ bandRoof R₀ h T X x y :=
  Finset.le_sup' (heightTerm R₀ h T X x y) (Finset.mem_univ j)

private theorem bandRoof_attained (R₀ : ℝ → ℝ) (h : ℝ) (T X : SurfaceData)
    (x : ℝ) (y : Y 2) :
    ∃ j, bandRoof R₀ h T X x y = heightTerm R₀ h T X x y j := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (heightTerm R₀ h T X x y)
  exact ⟨j,hj⟩

theorem joined_of_bands {P : FullBoundary.Problem 2 MHD.State} (u : Development P)
    (hu : Greatest u) {R₀ : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    {T X : SurfaceData} {a : Family → ℝ}
    (hbase : ∀ x, 0 < R₀ x-h/4)
    (hslope : ∀ x x', R₀ x-R₀ x' ≤ |x-x'|/2)
    (hold : ∀ t x (y : Y 2), 0 ≤ t → t < R₀ x → event t x y ∈ u.dom)
    (hpinch : ∀ i y, Nonempty (Pinch P (T i y) (X i y) y))
    (htime : ∀ i y, T i y-a i < 7*h/4)
    (hper : ∀ i j p, T i (transverse (shift j p)) = T i (transverse p) ∧
      X i (transverse (shift j p)) = X i (transverse p))
    (hangle : ∀ i y y', T i y-T i y'+(17/32)*|X i y-X i y'| ≤ dist y y'/32)
    (hband : ∀ i y x, |x-X i y| ≤ 64*h → a i < R₀ x ∧
      ∀ t, a i ≤ t → t < T i y → event t x y ∈ u.dom) :
    let R := bandRoof R₀ h T X
    Admissible R ∧ Joined P R T X ∧
      under R ⊆ u.dom ∧ face R ∩ frontier u.dom = contacts T X := by
  intro R
  have base (x) (y) : R₀ x-h/4 ≤ R x y := le_bandRoof R₀ h T X x y none
  have tents (i) (x) (y) : tentHeight T X i x y ≤ R x y :=
    le_bandRoof R₀ h T X x y (some i)
  have chooseMax (x) (y) := bandRoof_attained R₀ h T X x y
  have hpos (x) (y) := (hbase x).trans_le (base x y)
  have hwidth (i : Family) (y : Y 2) (x : ℝ)
      (hix : R₀ x-h/4 ≤ tentHeight T X i x y) : |x-X i y| < 64*h := by
    have he := (hband i y (X i y) (by simpa using (mul_nonneg (by norm_num : 0 ≤ (64:ℝ)) hh.le))).1
    have hs := hslope (X i y) x
    rw [abs_sub_comm (X i y) x] at hs
    unfold tentHeight at hix
    linarith only [he,htime i y,hs,hix]
  have liveTent (i : Family) (y : Y 2) (x t : ℝ)
      (hix : R₀ x-h/4 ≤ tentHeight T X i x y) (ht : 0 ≤ t) (htt : t < T i y) :
      event t x y ∈ u.dom := by
    obtain ⟨he,hc⟩ := hband i y x (hwidth i y x hix).le
    by_cases ha : a i ≤ t
    · exact hc t ha htt
    · exact hold t x y ht ((lt_of_not_ge ha).trans he)
  have cover : under R ⊆ u.dom := by
    intro p hp
    let x := longitudinal 2 p
    let y := transverse p
    let t := time 2 p
    change 0 ≤ t ∧ t < R x y at hp
    rw [← event_coordinates p]
    change event t x y ∈ u.dom
    obtain ⟨j,hj⟩ := chooseMax x y
    cases j with
    | none =>
        change R x y = R₀ x-h/4 at hj
        exact hold t x y hp.1 (hp.2.trans (hj.trans_lt (sub_lt_self _ (by positivity))))
    | some i =>
        change R x y = tentHeight T X i x y at hj
        exact liveTent i y x t ((base x y).trans_eq hj) hp.1
          (hp.2.trans_le (hj.trans_le (sub_le_self _ (mul_nonneg (by norm_num) (abs_nonneg _)))))
  have hJ : Joined P R T X := by
    refine ⟨hpos,fun p hp => ⟨u,cover hp⟩,?_,hpinch,?_⟩
    · intro i y
      have hlow : T i y ≤ R (X i y) y := by
        simpa [tentHeight] using tents i (X i y) y
      apply le_antisymm _ hlow
      by_contra! hgt
      obtain ⟨pin⟩ := hpinch i y
      apply (pin.on_boundary u hu).2
      apply cover
      simpa [under,top] using And.intro pin.positive.le hgt
    · intro x y hnc
      refine ⟨u,?_⟩
      obtain ⟨j,hj⟩ := chooseMax x y
      cases j with
      | none =>
          change R x y = R₀ x-h/4 at hj
          exact hold _ x y (hpos x y).le (hj.trans_lt (sub_lt_self _ (by positivity)))
      | some i =>
          change R x y = tentHeight T X i x y at hj
          have hx : x ≠ X i y := by
            intro hx
            apply hnc i _ hx
            simpa [tentHeight,hx] using hj
          apply liveTent i y x _ ((base x y).trans_eq hj) (hpos x y).le
          rw [hj,tentHeight]
          exact sub_lt_self _ (mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hx)))
  have hlong (j : Fin 2) (p : Space 2) : longitudinal 2 (shift j p) = longitudinal 2 p := by
    simp [shift,Cartesian.longitudinal,e,Pi.single_apply,Fin.succ_ne_zero]
  refine ⟨⟨hpos,?_,?_⟩,hJ,cover,hJ.boundary u hu⟩
  · intro j p
    change R (longitudinal 2 (shift j p)) (transverse (shift j p)) =
      R (longitudinal 2 p) (transverse p)
    rw [hlong]
    unfold R bandRoof
    congr 1
    funext k
    cases k with
    | none => rfl
    | some i => simp only [heightTerm,tentHeight,(hper i j p).1,(hper i j p).2]
  · intro p q
    let x := longitudinal 2 p
    let x' := longitudinal 2 q
    let y := transverse p
    let y' := transverse q
    change R x y - R x' y' ≤ _
    have hx : |x-x'| ≤ dist p q := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist p q (some 0)
    have hy : dist y y' ≤ dist p q := by
      apply (dist_pi_le_iff dist_nonneg).mpr
      intro j
      exact dist_le_pi_dist p q (some j.succ)
    obtain ⟨j,hj⟩ := chooseMax x y
    have hmono : R x y-R x' y' ≤
        heightTerm R₀ h T X x y j-heightTerm R₀ h T X x' y' j := by
      change R x y = heightTerm R₀ h T X x y j at hj
      rw [hj]
      exact sub_le_sub_left (le_bandRoof R₀ h T X x' y' j) _
    apply hmono.trans
    cases j with
    | none =>
        simp only [heightTerm]
        have := hslope x x'
        linarith only [this,hx,dist_nonneg (x := p) (y := q)]
    | some i =>
        simp only [heightTerm,tentHeight]
        have htri : |x'-X i y'|-|x-X i y| ≤ |x-x'|+|X i y-X i y'| := by
          have h := abs_sub_le x' x (X i y')
          rw [abs_sub_comm x' x] at h
          linarith only [h,abs_sub_le x (X i y) (X i y')]
        linarith only [htri,hangle i y y',hx,hy]

end MHDFourCusp.Cauchy

#print axioms MHDFourCusp.Cauchy.joined_of_bands


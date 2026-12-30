import MHDFourCusp.LowerMass
import MHDFourCusp.LowerCoreBudgetFixed
import MHDFourCusp.LowerMatrixUniform

/-!
# The lower source and longitudinal defect have different spacing powers

The longitudinal defect has its own normalized, amplitude-uniform
estimate. Applying the source test separately keeps its factor
μ^(-1/2); it need not be replaced by μ^(-9/10).
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerTest
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (positive lower raw weighted waveDamping bigBound sliceSup direct EndSigns)
open Recovery.Product (density LowerUniform Uniform Data Coefficients)
open StripNorm (UniformTest)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {U P m A J₀ F : ℝ} {L₂ : ℝ}

def regularPrice (N : ℕ) (U P L₂ : ℝ) :=
  LowerRows.price L₂ * (3 + Recovery.Product.rowCost N U P)

def exteriorPrice (N : ℕ) (U P L₂ J₀ : ℝ) :=
  (LowerRows.price L₂ * gapCost L₂ / J₀) * (3 + Recovery.Product.rowCost N U P)

theorem regularPrice_nonneg (hU : 0 ≤ U) (hP : 0 ≤ P) (hL : 1 ≤ L₂) :
    0 ≤ regularPrice N U P L₂ :=
  mul_nonneg (LowerRows.price_nonneg hL) (row_nonneg N hU hP)

theorem exteriorPrice_nonneg (hU : 0 ≤ U) (hP : 0 ≤ P) (hL : 1 ≤ L₂) (hj : 0 < J₀) :
    0 ≤ exteriorPrice N U P L₂ J₀ :=
  mul_nonneg (div_nonneg (mul_nonneg (LowerRows.price_nonneg hL) (gap_nonneg hL)) hj.le)
    (row_nonneg N hU hP)

/-- The complete source costs only three tenths. We leave it with
the half-power for the exterior inequality; the ninth tenths in
the original bound comes from the extra spatial derivative. -/
theorem err_scale_half (d : Data q N m U x) (p : Coefficients q N m P x) (ha : α ∈ lower N) :
    weight m α * √(q.J x) * errNorm q x α ≤
      Recovery.Product.rowCost N U P * m ^ (-(1:ℝ)/2) * Recovery.Product.size q N m x := by
  have he := d.complete_bound p (Recovery.Product.lower_pos ha) (Hierarchy.below ha).le
  rw [Recovery.Product.scale,← mul_div_assoc,
    le_div_iff₀ (Real.sqrt_pos.mpr d.smooth.valid.positive)] at he
  have hv : m ^ Recovery.Product.power α ≤
      m ^ (-(1:ℝ)/2) * m ^ (Recovery.Product.power α + 3/10) := by
    rw [← Real.rpow_add d.pos]
    exact Real.rpow_le_rpow_of_exponent_ge d.pos d.small (by linarith)
  unfold weight errNorm
  have hm := mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos d.pos (-(1:ℝ)/2)).le
  have ht := mul_le_mul_of_nonneg_right hv
    (mul_nonneg (Real.sqrt_nonneg (q.J x))
      (norm_nonneg (error α (operator q.e) (forcing q.e) (state q) x)))
  linarith only [hm,ht]

theorem exterior_product (d : Data q N m U x) (p : Coefficients q N m P x) (ha : α ∈ lower N) :
    (weight m α)^2 * (q.J x * jetNorm q x α * (jetNorm q x α + errNorm q x α)) ≤
      (3 + Recovery.Product.rowCost N U P) * m ^ (-(1:ℝ)/2) * density q N m x := by
  have h₁ := d.state_jet (Recovery.Product.lower_pos ha) (Hierarchy.below ha).le
  rw [← mul_assoc] at h₁
  have hμ : 1 ≤ m ^ (-(1:ℝ)/2) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge d.pos d.small (show -(1:ℝ)/2 ≤ 0 by norm_num)
  have h₂ : weight m α * √(q.J x) * (0:ℝ) ≤
      2 * m ^ (-(1:ℝ)/2) * Recovery.Product.size q N m x := by
    rw [mul_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos d.pos _).le) (Real.sqrt_nonneg _)
  rw [← d.size_sq]
  simpa only [add_zero] using
    transverse d.smooth.valid.positive.le (weight_nonneg d.pos α)
      (norm_nonneg _) (norm_nonneg _) (le_refl (0:ℝ)) hμ (Real.sqrt_nonneg _)
      h₁ (err_scale_half d p ha) h₂

variable {e : PressureRows.Eigen} {ε C : ℝ}
  (test : UniformTest (symbols e) Top.form K M H)
  (hz : LowerMatrix.normalized ε (state q x) ∈ K)
  (d : Data q N m U x) (p : Coefficients q N m P x)
include test hz d p in
theorem pair_projected_split (he : 0 < ε) (hε : ε ≤ 1) (heq : q.e = e.scaled ε)
    (ha : α ∈ lower N) (hc : 0 < c) (hb : LowerRows.Bounds q x L₂) (hC : 0 ≤ C)
    (hm : |(graph q cut ν).fields.m x| ≤ 1/2) (hj : 0 < J₀)
    (hd : 0 ≤ (graph q cut ν).fields.m' x)
    (ht : projectedLevel N C L₂ M H ≤ c * (graph q cut ν).fields.m' x ∨ J₀ ≤ q.J x)
    (herror : projectedLevel N C L₂ M H ≤ c * (graph q cut ν).fields.m' x →
       weight m α * projectedErrNorm q x α ≤ C *
        (major q cut ν N m M H x + m ^ (-(3:ℝ)/10) * Recovery.Product.size q N m x)) :
    (weight m α)^2 * sources q cut ν α x ≤
      1/4 * ((weight m α)^2 * (graph q cut ν).central (field q α) x) +
        share N c * pool q cut ν N m x +
        regularPrice N U P L₂ * ρ m * density q N m x +
        exteriorPrice N U P L₂ J₀ * m ^ (-(1:ℝ)/2) * density q N m x := by
  let V := (3 + Recovery.Product.rowCost N U P) * m ^ (-(1:ℝ)/2) * density q N m x
  let F₀ := LowerRows.price L₂ * gapCost L₂ / J₀
  have hL := LowerRows.price_nonneg hb.one
  have hF := div_nonneg (mul_nonneg hL (gap_nonneg hb.one)) hj.le
  have hV : 0 ≤ V := mul_nonneg
    (mul_nonneg (row_nonneg N d.nonneg p.pos) (Real.rpow_pos_of_pos d.pos _).le)
    d.density_nonneg
  have h₁ : (weight m α)^2 * projectedSingular q α x L₂ ≤
      1/4 * ((weight m α)^2 * (graph q cut ν).central (field q α) x) +
        share N c * pool q cut ν N m x + F₀ * V := by
    rcases ht with hh|hh
    · exact (central_projected_fixed test hz d he hε heq ha hc hb.one hC hd hh (herror hh)).trans
        (le_add_of_nonneg_right (mul_nonneg hF hV))
    · have hproj : projectedErrNorm q x α ≤ errNorm q x α :=
        LowerRows.project_norm_le _
      have hmono : projectedSingular q α x L₂ ≤ singular q α x L₂ :=
        mul_le_mul_of_nonneg_left (add_le_add_left hproj _)
          (mul_nonneg hL (show 0 ≤ image q α x from norm_nonneg _))
      have he' := exterior hj hh hL (norm_nonneg _) (norm_nonneg _) (le_refl (0:ℝ))
        (gap_nonneg hb.one) (image_le hb α) (by simpa only [add_zero] using exterior_product d p ha)
      have hz' : 0 ≤ (graph q cut ν).central (field q α) x :=
        mul_nonneg hd (StripNorm.form_nonneg (metric_fixed test hz)
          ((Top.c q x).M (Top.Z q α x)))
      exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg _)).trans
        (he'.trans (le_add_of_nonneg_left (add_nonneg
          (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hz'))
          (mul_nonneg (share_pos N hc).le (pool_pos_fixed test hz d cut ν)))))
  have hr := mul_le_mul_of_nonneg_left (regular d p ha) hL
  have h₃ := mul_le_mul_of_nonneg_left ((le_abs_self (sources q cut ν α x)).trans
    (LowerRows.estimate_projected d.smooth hb hm α)) (sq_nonneg (weight m α))
  unfold regularPrice exteriorPrice
  unfold F₀ V projectedSingular projectedErrNorm at h₁
  unfold jetNorm at h₁ hr
  unfold errNorm at hr
  unfold nextNorm at hr
  unfold image at h₁
  linarith only [h₁,hr,h₃]


def sourceFee (N : ℕ) (U P L₂ c : ℝ) :=
  ((lower N).card : ℝ) * (regularPrice N U P L₂ + share N c)

def slowFee (N : ℕ) (U P L₂ J₀ F : ℝ) :=
  ((lower N).card : ℝ) * (exteriorPrice N U P L₂ J₀ + F)


section FixedPoint
variable (he : 0 < ε) (hε : ε ≤ 1) (heq : q.e = e.scaled ε)
  (a : Bounds b q cut ν δ c L) (hx : ∀ f : Point → Prop, b.On f → f x) (hc : 0 < c)
  (hb : LowerRows.Bounds q x L₂) (hj : 0 < J₀) (hC : 0 ≤ C)
  (ht : projectedLevel N C L₂ M H ≤ c * (graph q cut ν).fields.m' x ∨ J₀ ≤ q.J x)
  (herror : ∀ β ∈ lower N,
    projectedLevel N C L₂ M H ≤ c * (graph q cut ν).fields.m' x →
    weight m β * projectedErrNorm q x β ≤ C *
      (major q cut ν N m M H x + m ^ (-(3:ℝ)/10) * Recovery.Product.size q N m x))
  (hn : 0 ≤ F)
  (hd : ∀ β : Word, |LowerMatrix.defect (graph q cut ν).fields x (Top.Z q β x)| ≤
      1/4 * damp q cut ν c β x + F * m ^ (-(1:ℝ)/2) * raw q N β x)
include test hz d p he hε heq a hx hc hb hj hC ht herror hn hd

theorem word_projected_split (ha : α ∈ lower N) :
    (weight m α)^2 * err q cut ν α x ≤
      1/2 * ((weight m α)^2 * damp q cut ν c α x) -
        c/4 * ((weight m α)^2 * yz q cut ν α x) +
        share N c * total q cut ν N m x +
        (regularPrice N U P L₂ + share N c) * ρ m * density q N m x +
        (exteriorPrice N U P L₂ J₀ + F) * m ^ (-(1:ℝ)/2) * density q N m x := by
  have h₁ := pair_projected_split test hz d p he hε heq ha hc hb hC
    (small_multiplier a hx) hj (mul_nonneg a.test (hx _ a.growing)) ht (herror α ha)
  have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hd α)) (sq_nonneg (weight m α))
  have h₃ : (weight m α)^2 * raw q N α x ≤ density q N m x := by
    rw [square d.pos]
    exact d.column (Recovery.Product.lower_pos ha) (Hierarchy.below ha).le
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hn (Real.rpow_pos_of_pos d.pos (-(1:ℝ)/2)).le)
  rw [split_error]
  unfold pool at h₁
  unfold damp yz at *
  unfold PressureEnergy.Graph.damping at h₂ ⊢
  linarith only [h₁,h₂,h₄]

theorem sum_projected_split :
    aggregate N m (err q cut ν) x ≤
      1/2 * aggregate N m (damp q cut ν c) x +
        sourceFee N U P L₂ c * ρ m * density q N m x +
        slowFee N U P L₂ J₀ F * m ^ (-(1:ℝ)/2) * density q N m x := by
  have he := Finset.sum_le_sum (s := lower N)
    (fun α ha => word_projected_split test hz d p he hε heq a hx hc hb hj hC ht herror hn hd (α := α) ha)
  have hv := mul_le_mul_of_nonneg_right (share_sum N hc) (total_nonneg_fixed test hz cut ν N m)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at he
  unfold aggregate sourceFee slowFee
  unfold total at he hv
  linarith only [he,hv]
end FixedPoint

variable {B Cᵣ δ₁ S V : ℝ}

theorem mass_projected_split (h : Tube b q cut u r R D c₀)
    (g : Recovery.Bounds q.e u r R δ₁ B M H Cᵣ K) (a : Bounds b q cut ν δ c L)
    (hc : 0 < c) (e : EndSigns b q V)
    (p : Uniform q.e K N (bigBound S R V L) P)
    {ep : PressureRows.Eigen} {ε₀ Cₚ Mₚ Hₚ : ℝ} {Kₚ : Set Q}
    (he₀ : 0 < ε₀) (hε₀ : ε₀ ≤ 1) (heq₀ : q.e = ep.scaled ε₀)
    (test₀ : UniformTest (symbols ep) Top.form Kₚ Mₚ Hₚ)
    (hk₀ : b.On (fun x => LowerMatrix.normalized ε₀ (state q x) ∈ Kₚ))
    (hb : b.On (fun x => LowerRows.Bounds q x L₂))
    (hj : 0 < J₀) (hn : 0 ≤ F) (hCₚ : 0 ≤ Cₚ)
    (hd : ∀ β : Word, b.On (fun x => ∀ m : ℝ, 0 < m → m ≤ q.J x →
        |LowerMatrix.defect (graph q cut ν).fields x (Top.Z q β x)| ≤
          1/4 * damp q cut ν c β x + F * m ^ (-(1:ℝ)/2) * raw q N β x))
    (he : b.On (fun x => projectedLevel N Cₚ L₂ Mₚ Hₚ ≤
      c * (graph q cut ν).fields.m' x ∨ J₀ ≤ q.J x))
    (hcore : b.On (fun x => ∀ m : ℝ, 0 < m → m ≤ q.J x → ∀ α ∈ lower N,
      projectedLevel N Cₚ L₂ Mₚ Hₚ ≤ c * (graph q cut ν).fields.m' x →
      weight m α * projectedErrNorm q x α ≤ Cₚ *
        (major q cut ν N m Mₚ Hₚ x + m ^ (-(3:ℝ)/10) * Recovery.Product.size q N m x)))
    (ht : t ∈ Icc b.start b.stop) (ha : sliceSup b q N S t) :
    volume b q cut ν N t ≤ 1/2 * weighted b q (lower N) (waveDamping b q cut ν c) t +
      (sourceFee N (bigBound S R V L) P L₂ c * ρ (μ b q t) +
        slowFee N (bigBound S R V L) P L₂ J₀ F * μ b q t ^ (-(1:ℝ)/2)) * direct b q N t := by
  let m := μ b q t
  let F' := sourceFee N (bigBound S R V L) P L₂ c * ρ m +
    slowFee N (bigBound S R V L) P L₂ J₀ F * m ^ (-(1:ℝ)/2)
  have hm : 0 < m := h.clock.pos t ht
  have hw := Hierarchy.full_slope h a e ht
  obtain ⟨hj₁,hh⟩ := mass_aggregate (err q cut ν) hm ht
    (fun α => ((h.column α).strip ν).errors ((h.column α).local_balance ν)) N
  obtain ⟨hd₁,hv⟩ := mass_aggregate (damp q cut ν c) hm ht
    (fun α => ((h.column α).strip ν).damping c) N
  obtain ⟨hg,hr⟩ := Recovery.Product.density_mass h ht N
  have hx := (hd₁.const_mul (1/2)).add (hg.const_mul F')
  have hu := Hierarchy.mass_at hj₁ hx ht (by
    intro z hz
    have hpoint := h.toStrip.lower ht hz
    have hh' := sum_projected_split test₀ (hk₀ t ht z hz)
      (Recovery.Product.slice_data h ht ha hw hz) (p.at_slice g h ht ha hw hz)
      he₀ hε₀ heq₀ a (fun _ hv => hv t ht z hz) hc
      (hb t ht z hz) hj hCₚ (he t ht z hz)
      (fun β hβ => hcore t ht z hz m hm hpoint β hβ) hn
      (fun β => hd β t ht z hz m hm hpoint)
    dsimp only [F'] at *
    rw [add_mul]
    exact hh'.trans_eq (add_assoc _ _ _))
  rw [hh,(hd₁.const_mul (1/2)).mass_add (hg.const_mul F') ht,
      b.mass_const_mul,b.mass_const_mul,hv,hr] at hu
  exact hu

end MHDFourCusp.MHD.PressureWord.LowerTest
end

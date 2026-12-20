import ConeBox

/-!
# A plane reference in label coordinates

The state depends only on the label. The position on each labelled
trajectory is affine in time. Its label derivative can change sign,
so this construction still describes the reference at first contact.
-/
namespace Cusp.SimpleWave

open Filter Set Frame Normal Chain FromGraph StripNorm
open scoped Topology ContDiff

noncomputable section

variable {κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def planePosition (π θ : D →L[ℝ] ℝ) (ξ speed : ℝ → ℝ) (x : D) : ℝ :=
  ξ (π x) + θ x * speed (π x)

def planeState (ι : Type) (π θ : D →L[ℝ] ℝ) (Γ : ℝ → E) (ξ speed : ℝ → ℝ)
    (x : D) : Q ι E :=
  (Γ (π x), (deriv ξ (π x) + θ x * deriv speed (π x), 0), 0, 0)

variable {Γ : ℝ → E} {ξ speed : ℝ → ℝ} {e : κ → D} {a t : κ}

theorem planePosition_smooth (π θ : D →L[ℝ] ℝ) (hξ : ContDiff ℝ ∞ ξ)
    (hs : ContDiff ℝ ∞ speed) :
    ContDiff ℝ ∞ (planePosition π θ ξ speed) :=
  (hξ.comp π.contDiff).add (θ.contDiff.mul (hs.comp π.contDiff))

theorem planeState_smooth (ι : Type) [Fintype ι] (π θ : D →L[ℝ] ℝ)
    (hΓ : ContDiff ℝ ∞ Γ) (hξ : ContDiff ℝ ∞ ξ) (hs : ContDiff ℝ ∞ speed) :
    ContDiff ℝ ∞ (planeState ι π θ Γ ξ speed) := by
  have hj := planePosition_smooth π θ (contDiff_infty_iff_deriv.mp hξ).2
    (contDiff_infty_iff_deriv.mp hs).2
  exact (hΓ.comp π.contDiff).prodMk ((hj.prodMk contDiff_const).prodMk contDiff_const)

theorem plane_zero (ι : Type) [Fintype ι] (π θ : D →L[ℝ] ℝ)
    (Γ : ℝ → E) (ξ speed : ℝ → ℝ) (x : D) :
    ∀ᶠ z in 𝓝 x, H ι E (planeState ι π θ Γ ξ speed z) = 0 ∧
      (G ι E (planeState ι π θ Γ ξ speed z)).2 = 0 :=
  Eventually.of_forall fun _ => ⟨rfl,rfl⟩

theorem state_derivative (hΓ : ContDiff ℝ ∞ Γ) (π : D →L[ℝ] ℝ)
    (e : κ → D) (i : κ) (x : D) :
    mixed e [i] (Γ ∘ π) x = π (e i) • deriv Γ (π x) := by
  have h := ((contDiff_infty_iff_deriv.mp hΓ).1 (π x)).hasDerivAt.hasFDerivAt
  exact DFunLike.congr_fun (h.comp x π.hasFDerivAt).fderiv (e i)

/-- The two summands arise from differentiating the label and the clock. -/
theorem position_derivative (hξ : ContDiff ℝ ∞ ξ) (hs : ContDiff ℝ ∞ speed)
    (π θ : D →L[ℝ] ℝ) (e : κ → D) (i : κ) (x : D) :
    mixed e [i] (planePosition π θ ξ speed) x =
      deriv ξ (π x) * π (e i) + (θ x * (deriv speed (π x) * π (e i)) +
        speed (π x) * θ (e i)) := by
  have h := ((contDiff_infty_iff_deriv.mp hξ).1 (π x)).hasDerivAt.comp_hasFDerivAt
    x π.hasFDerivAt
  have h' := ((contDiff_infty_iff_deriv.mp hs).1 (π x)).hasDerivAt.comp_hasFDerivAt
    x π.hasFDerivAt
  exact DFunLike.congr_fun (h.add (θ.hasFDerivAt.mul h')).fderiv (e i)

theorem spacing_derivative (ι : Type) [Fintype ι] (hΓ : ContDiff ℝ ∞ Γ)
    (hξ : ContDiff ℝ ∞ ξ) (hs : ContDiff ℝ ∞ speed)
    (π θ : D →L[ℝ] ℝ) (e : κ → D) (i : κ) (x : D) :
    (mixed e [i] (planeState ι π θ Γ ξ speed) x).2.1.1 =
      mixed e [i] (planePosition π θ (deriv ξ) (deriv speed)) x := by
  have h := ((contDiff_infty_iff_fderiv.mp (planeState_smooth ι π θ hΓ hξ hs)).1 x).hasFDerivAt
  exact (DFunLike.congr_fun h.snd.fst.fst.fderiv (e i)).symm

variable {π θ : D →L[ℝ] ℝ}

theorem plane_rate (ι : Type) [Fintype ι] (hΓ : ContDiff ℝ ∞ Γ)
    (hξ : ContDiff ℝ ∞ ξ) (hs : ContDiff ℝ ∞ speed)
    (hπt : π (e t) = 0) (hθt : θ (e t) = 1) (x : D) :
    (mixed e [t] (planeState ι π θ Γ ξ speed) x).2.1.1 = deriv speed (π x) := by
  rw [spacing_derivative ι hΓ hξ hs,
    position_derivative (contDiff_infty_iff_deriv.mp hξ).2
      (contDiff_infty_iff_deriv.mp hs).2]
  simp [hπt,hθt]

variable {ι : Type} {y : ι → κ}

omit [NormedSpace ℝ E] in
theorem plane_phi_y (hξ : ContDiff ℝ ∞ ξ) (hs : ContDiff ℝ ∞ speed)
    (hπy : ∀ i, π (e (y i)) = 0) (hθy : ∀ i, θ (e (y i)) = 0)
    (x : D) (i : ι) :
    mixed e [y i] (planePosition π θ ξ speed) =ᶠ[𝓝 x]
      fun z => (planeState ι π θ Γ ξ speed z).2.1.2 i := by
  filter_upwards with z
  rw [position_derivative hξ hs]
  simp [hπy,hθy,planeState]

variable [Fintype ι]

theorem plane_spacing (hΓ : ContDiff ℝ ∞ Γ) (hξ : ContDiff ℝ ∞ ξ)
    (hs : ContDiff ℝ ∞ speed)
    (hπy : ∀ i, π (e (y i)) = 0) (hθy : ∀ i, θ (e (y i)) = 0)
    (x : D) (i : ι) :
    ∀ᶠ z in 𝓝 x, (G ι E (mixed e [y i] (planeState ι π θ Γ ξ speed) z)).1 = 0 := by
  filter_upwards with z
  rw [G_apply,spacing_derivative ι hΓ hξ hs,
    position_derivative (contDiff_infty_iff_deriv.mp hξ).2
      (contDiff_infty_iff_deriv.mp hs).2]
  simp [hπy,hθy]

variable [DecidableEq ι] {b : Symbols ι E} {labels : Set ℝ} {x : D}

/-- Only the identities on the open label interval are needed.
In particular no inverse physical chart is used for the reference. -/
theorem plane_reference (hΓ : ContDiff ℝ ∞ Γ) (hξ : ContDiff ℝ ∞ ξ)
    (hs : ContDiff ℝ ∞ speed) (hπa : π (e a) = 1) (hθa : θ (e a) = 0)
    (hπt : π (e t) = 0) (hθt : θ (e t) = 1)
    (hop : IsOpen labels)
    (hΓ' : ∀ z ∈ labels, deriv Γ z = b.R (Γ z,0))
    (hs' : ∀ z ∈ labels, speed z = b.Λ (Γ z,0)) (hx : π x ∈ labels) :
    Frozen.LabelReference e t a b (planeState ι π θ Γ ξ speed)
      (planePosition π θ ξ speed) x := by
  have labels' : ∀ᶠ z in 𝓝 x, π z ∈ labels :=
    π.continuous.continuousAt.eventually (hop.mem_nhds hx)
  refine ⟨⟨?_,?_⟩,planePosition_smooth π θ hξ hs,?_,?_⟩
  · filter_upwards with z
    have hH : H ι E (planeState ι π θ Γ ξ speed z) = 0 := rfl
    rw [Frozen.label_sigma_plane b hH,zero_smul,sub_zero]
    change mixed e [t] (Γ ∘ π) z = -Compatible.flux b (planeState ι π θ Γ ξ speed z)
    rw [state_derivative hΓ,hπt,zero_smul]
    simp [Compatible.flux,Symbols.coeff_V,Symbols.model_W,planeState]
  · filter_upwards [labels'] with z hz
    have hH : H ι E (planeState ι π θ Γ ξ speed z) = 0 := rfl
    rw [Frozen.label_sigma_plane b hH,mul_zero,sub_zero,position_derivative hξ hs]
    simp only [hπt,hθt,mul_zero,mul_one,zero_add]
    exact hs' _ hz
  · filter_upwards with z
    rw [position_derivative hξ hs]
    simp only [hπa,hθa,mul_zero,mul_one,add_zero]
    rfl
  · filter_upwards [labels'] with z hz
    change mixed e [a] (Γ ∘ π) z = b.R (Γ (π z),0)
    rw [state_derivative hΓ,hπa,one_smul]
    exact hΓ' _ hz

end
end Cusp.SimpleWave

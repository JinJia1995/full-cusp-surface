import MHDFourCusp.Divergence

/-!
# A spatial formula for the time derivative of pressure spacing

Let G be the spacing in a pressure coordinate with slope εσ. To compare
two solutions at the same physical point, use a common positive weight J.
Write Hⱼ = J ∂ⱼU / ε and Qⱼ = J² ∂ₓ∂ⱼU / ε. In particular H₀(p) = σJ/G.

We differentiate the pressure equation once in x and divide by pressure.
The coefficient of ∑ⱼ Qⱼ(vⱼ) is then independent of the solution. This
lets us subtract the two equations without estimating the large second
derivatives of the plane velocity.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation
open MHD MHD.Divergence Filter Topology
open scoped ContDiff

abbrev Values := Slot → ℝ
abbrev Columns := Fin 3 → Values
abbrev Jet := Values × Columns

def grad (U : Field) (z : Point) (j : Fin 3) (k : Slot) := D (dx j) (field U k) z

def mixed (U : Field) (z : Point) (j : Fin 3) (k : Slot) :=
  D (dx 0) (D (dx j) (field U k)) z

def jet (ε J : ℝ) (U : Field) (z : Point) : Jet :=
  (fun k => U z k, fun j k => J / ε * grad U z j k)

def tensor (ε J : ℝ) (U : Field) (z : Point) : Columns :=
  fun j k => J^2 / ε * mixed U z j k

/-- The pressure equation reads pₜ + work(U, ∇U) = 0. -/
def work (u : Values) (H : Columns) : ℝ :=
  ∑ j, (u (v j) * H j p + gamma * u p * H j (v j))

def speed (w : Jet) := work w.1 w.2 / w.2 0 p
def scale (w : Jet) := w.2 0 p ^ 2 / w.1 p
def quadratic (w : Jet) := work (w.2 0) w.2 / w.1 p
def transport (w : Jet) (j : Fin 3) :=
  (w.1 (v j) - if j = 0 then speed w else 0) / w.1 p

def Law (ε σ : ℝ) (w : Jet) (Q : Columns) (T : ℝ) : Prop :=
  scale w * T = σ * (ε * quadratic w +
    ∑ j, (transport w j * Q j p + gamma * Q j (v j)))

variable {U : Field} {z : Point} {ε σ J s c T : ℝ}

theorem pressure (h : DifferentiableAt ℝ U z) (hs : SolvesAt U z) :
    D dt (field U p) z + work (fun k => U z k) (grad U z) = 0 := by
  have he := pressure_transport h hs
  rw [D_flow] at he
  simp only [work,grad,D_field h,spatial,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [D_field h,divV,spatial] at he
  linarith only [he]

theorem differentiated (h : ContDiffAt ℝ 2 U z) (hs : ∀ᶠ a in 𝓝 z, SolvesAt U a) :
    D dt (D (dx 0) (field U p)) z + (work (grad U z 0) (grad U z) +
      work (fun k => U z k) (mixed U z)) = 0 := by
  let F := fun j : Fin 3 => fun a =>
    field U (v j) a * D (dx j) (field U p) a +
      gamma * field U p a * D (dx j) (field U (v j)) a
  have eq : (fun a => D dt (field U p) a + ∑ j, F j a) =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
    filter_upwards [hs,h.eventually (by simp)] with a ha hd
    exact pressure (hd.differentiableAt (by decide)) ha
  have hz : D (dx 0) (fun a => D dt (field U p) a + ∑ j, F j a) z = 0 := by
    rw [D,eq.fderiv_eq,fderiv_const]
    rfl
  have hv := field_diff (h.differentiableAt (by decide))
  have hx (j : Fin 3) (k : Slot) := D_diff (field_smooth h k) (dx j)
  have hp := (differentiableAt_const (𝕜 := ℝ) (x := z) gamma).mul (hv p)
  have hf (j : Fin 3) : DifferentiableAt ℝ (F j) z :=
    ((hv (v j)).mul (hx j p)).add (hp.mul (hx j (v j)))
  rw [D_add (D_diff (field_smooth h p) dt) (DifferentiableAt.sum (fun j _ => hf j)),
    D_comm (field_smooth h p) (dx 0) dt,D_sum hf] at hz
  have he (j : Fin 3) : D (dx 0) (F j) z =
      (grad U z 0 (v j) * grad U z j p + gamma * grad U z 0 p * grad U z j (v j)) +
      (U z (v j) * mixed U z j p + gamma * U z p * mixed U z j (v j)) := by
    have hc : D (dx 0) (fun _ : Point => gamma) z = 0 := by simp [D]
    unfold F
    rw [D_add ((hv (v j)).mul (hx j p)) (hp.mul (hx j (v j))),
      D_mul (hv (v j)) (hx j p),D_mul hp (hx j (v j)),
      D_mul (differentiableAt_const gamma) (hv p),hc]
    simp only [grad,mixed,field]
    ring
  simp only [he,Finset.sum_add_distrib] at hz
  simpa only [work,Finset.sum_add_distrib] using hz

theorem work_scale (a : ℝ) (u : Values) (H : Columns) :
    work u (fun j k => a * H j k) = a * work u H := by
  rw [work,work,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem work_square (a : ℝ) (H : Columns) :
    work (fun k => a * H 0 k) (fun j k => a * H j k) = a^2 * work (H 0) H := by
  rw [work,work,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem transport_sum (w : Jet) (Q : Columns) (hp : w.1 p ≠ 0) :
    ∑ j, (transport w j * Q j p + gamma * Q j (v j)) =
      (work w.1 Q - speed w * Q 0 p) / w.1 p := by
  rw [eq_div_iff hp,Finset.sum_mul]
  have he (j : Fin 3) :
      (transport w j * Q j p + gamma * Q j (v j)) * w.1 p =
      (w.1 (v j) * Q j p + gamma * w.1 p * Q j (v j)) -
        (if j = 0 then speed w * Q j p else 0) := by
    unfold transport
    split <;> field_simp <;> ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,work]

theorem law_of_raw (he : ε ≠ 0) (hj : J ≠ 0) (hp : U z p ≠ 0)
    (hx : grad U z 0 p ≠ 0) (hc : work (fun k => U z k) (grad U z) = c * grad U z 0 p)
    (ht : grad U z 0 p ^ 2 * T = ε * σ * (work (grad U z 0) (grad U z) +
      work (fun k => U z k) (mixed U z) - c * mixed U z 0 p)) :
    Law ε σ (jet ε J U z) (tensor ε J U z) T := by
  have hv : speed (jet ε J U z) = c := by
    simp only [speed,jet,work_scale,hc]
    field_simp
    ring
  unfold Law
  rw [transport_sum _ _ hp,hv]
  have h₁ : quadratic (jet ε J U z) =
      (J/ε)^2 * work (grad U z 0) (grad U z) / U z p :=
    congrArg (· / U z p) (work_square (J/ε) (grad U z))
  have h₂ : work (jet ε J U z).1 (tensor ε J U z) =
      J^2/ε * work (fun k => U z k) (mixed U z) :=
    work_scale (J^2/ε) _ _
  rw [h₁,h₂]
  simp only [scale,jet,tensor]
  rw [show J^2/ε = ε*(J/ε)^2 by field_simp; ring]
  simp only [div_eq_mul_inv]
  linear_combination (J * ε⁻¹)^2 * (U z p)⁻¹ * ht

/-- Along a fixed pressure label, the pressure is constant and G pₓ = εσ.
These two identities determine the physical speed and the derivative of G. -/
theorem law {path : ℝ → Point} {G : ℝ → ℝ}
    (h : ContDiffAt ℝ 2 U (path s)) (hs : ∀ᶠ a in 𝓝 (path s), SolvesAt U a)
    (he : ε ≠ 0) (hσ : σ ≠ 0) (hj : J ≠ 0)
    (hc : HasDerivAt path (dt + c • dx 0) s) (ht : HasDerivAt G T s)
    (hP : ∀ᶠ a in 𝓝 s, field U p (path a) = field U p (path s))
    (hG : ∀ᶠ a in 𝓝 s, G a * grad U (path a) 0 p = ε * σ) :
    Law ε σ (jet ε J U (path s)) (tensor ε J U (path s)) T := by
  have h₁ := (field_diff (h.differentiableAt (by decide)) p).hasFDerivAt.comp_hasDerivAt s hc
  have h₂ := ((D_diff (field_smooth h p) (dx 0)).hasFDerivAt.comp_hasDerivAt s hc)
  have h₃ := h₁.unique ((hasDerivAt_const s (field U p (path s))).congr_of_eventuallyEq hP)
  have h₄ := (ht.mul h₂).unique ((hasDerivAt_const s (ε*σ)).congr_of_eventuallyEq hG)
  rw [map_add,map_smul,smul_eq_mul] at h₃ h₄
  change D dt (field U p) (path s) + c * grad U (path s) 0 p = 0 at h₃
  change T * grad U (path s) 0 p + G s *
    (D dt (D (dx 0) (field U p)) (path s) + c * mixed U (path s) 0 p) = 0 at h₄
  have hx : grad U (path s) 0 p ≠ 0 :=
    right_ne_zero_of_mul (a := G s) (by rw [hG.self_of_nhds]; exact mul_ne_zero he hσ)
  have hp : 0 < U (path s) p := hs.self_of_nhds.1
  refine law_of_raw he hj hp.ne' hx (c := c) ?_ ?_
  · linarith only [h₃,pressure (h.differentiableAt (by decide)) hs.self_of_nhds]
  rw [← hG.self_of_nhds]
  linear_combination grad U (path s) 0 p * h₄ -
    G s * grad U (path s) 0 p * differentiated h hs

end MHDFourCusp.Terminal.ClockVariation
end

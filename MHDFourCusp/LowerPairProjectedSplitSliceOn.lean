import MHDFourCusp.LowerPairProjectedSplit
import MHDFourCusp.RecoveryUnitProduct

/-! The source callback is tested only at the current physical slice. -/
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

variable {B Cᵣ δ₁ S V : ℝ}

theorem mass_projected_split_slice_on (h : Tube b q cut u r R D c₀)
    (hk : b.On (fun x => state q x ∈ K)) (a : Bounds b q cut ν δ c L)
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
    (ht : t ∈ Icc b.start b.stop) (ha : sliceSup b q N S t)
    (hcore : ∀ z ∈ Icc b.lo b.hi, ∀ α ∈ lower N,
      projectedLevel N Cₚ L₂ Mₚ Hₚ ≤ c * (graph q cut ν).fields.m' (event t z) →
      weight (μ b q t) α * projectedErrNorm q (event t z) α ≤ Cₚ *
        (major q cut ν N (μ b q t) Mₚ Hₚ (event t z) +
          (μ b q t) ^ (-(3:ℝ)/10) * Recovery.Product.size q N (μ b q t) (event t z))) :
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
      (Recovery.Product.slice_data h ht ha hw hz) (p.at_slice_units hk h ht ha hw hz)
      he₀ hε₀ heq₀ a (fun _ hv => hv t ht z hz) hc
      (hb t ht z hz) hj hCₚ (he t ht z hz)
      (fun β hβ => hcore z hz β hβ) hn
      (fun β => hd β t ht z hz m hm hpoint)
    dsimp only [F'] at *
    rw [add_mul]
    exact hh'.trans_eq (add_assoc _ _ _))
  rw [hh,(hd₁.const_mul (1/2)).mass_add (hg.const_mul F') ht,
      b.mass_const_mul,b.mass_const_mul,hv,hr] at hu
  exact hu

end MHDFourCusp.MHD.PressureWord.LowerTest
end

#print axioms MHDFourCusp.MHD.PressureWord.LowerTest.mass_projected_split_slice_on

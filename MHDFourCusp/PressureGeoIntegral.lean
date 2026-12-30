import MHDFourCusp.PressureGeoCost

/-!
# Paying for the geometric rows

After the coefficient estimate the only volume source of the geometric
rows is an ordinary sum of five squares of the commuted errors. We keep
the positive power of the spatial minimum in front of this sum.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (UniformTest testedCost topWords lowPower)
open scoped ContDiff
open Cusp.Equivalence (Compare)
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

variable {P F B : ℝ}

def sourceSq (q : Chart) (α : Word) (x : Point) := StripNorm.rawSquare (source q α x)

theorem source_cont (h : Smooth q x) (α : Word) : ContinuousAt (sourceSq q α) x := by
  have he := (h.error_smooth α).continuousAt
  have hv : ContinuousAt (fun z => (source q α z).v) x := he.snd.fst.fst
  have hj : ContinuousAt (fun z => (source q α z).j) x := he.fst
  have hc (i : Fin 2) : ContinuousAt (fun z => (source q α z).compat i) x :=
    (continuous_apply i).continuousAt.comp he.snd.fst.snd.fst
  have hk (i : Fin 2) : ContinuousAt (fun z => (source q α z).k i) x :=
    (continuous_apply i).continuousAt.comp he.snd.fst.snd.snd
  have hw (i : Fin 2) : ContinuousAt (fun z => (source q α z).w i) x :=
    (continuous_apply i).continuousAt.comp he.snd.snd.snd.fst
  unfold sourceSq
  simp only [StripNorm.rawSquare,Equivalence.sq,Fin.sum_univ_two]
  exact ((((hv.norm.pow 2).add (((hc 0).norm.pow 2).add ((hc 1).norm.pow 2))).add
    (((hk 0).norm.pow 2).add ((hk 1).norm.pow 2))).add
      (((hw 0).norm.pow 2).add ((hw 1).norm.pow 2))).add (hj.pow 2)

def geoTerm (q : Chart) (α : Word) (x : Point) :=
  Geometry.product q α x + Geometry.coefficient q α x

def sourceFactor (M H m : ℝ) := m ^ ((4:ℝ)/5) * StripNorm.geoSourceCost (Fin 2) M H

theorem combined (hs : Smooth q x) (hj : q.J x ≤ 1)
    (g : UniformTest (symbols q.e) Top.form K M H)
    (hk : state q x ∈ K) {m : ℝ} (hm : 0 < m) {G : ℝ} (N : ℕ) (α : Word)
    (h : |Geometry.coefficient q α x| ≤ G * raw q N α x) :
    geoTerm q α x ≤ m ^ (-(4:ℝ)/5) * Geometry.current q α .t x +
      sourceFactor M H m * sourceSq q α x + G * raw q N α x := by
  have hu := g.geo_source_bound (jet α (state q) x) (source q α x) hk
    hs.valid.positive.le hj hm
  have eq : (symbols q.e).coeff (state q x) = Top.c q x := rfl
  rw [eq] at hu
  exact add_le_add ((le_abs_self _).trans hu) ((le_abs_self _).trans h)

def errorSum (b : Box) (q : Chart) (N : ℕ) :=
  weighted b q (positive N) (fun α => b.mass (sourceSq q α))

def geoSum (b : Box) (q : Chart) (N : ℕ) :=
  weighted b q (positive N) (fun α => b.mass (geoTerm q α))

variable (h : Tube b q cut u r R D c₀)
include h

theorem source_joint (α : Word) : b.Joint (sourceSq q α) :=
  Box.Joint.of_at fun _ hs _ hz => source_cont (h.smooth _ hs _ hz) α

theorem geo_joint (α : Word) : b.Joint (geoTerm q α) := by
  refine ContinuousOn.congr (h.geometric α).total ?_
  rintro ⟨s,z⟩ ⟨hs,hz⟩
  exact ((h.smooth s hs z hz).geo_balance α).symm

theorem geo_mass (g : UniformTest (symbols q.e) Top.form K M H)
    (v : StripNorm.GeoRange (symbols q.e) K D P)
    (s : StripNorm.GeoFormCost (symbols q.e) Top.form K D P F)
    (hF : 0 ≤ F) (hk : b.On (fun x => state q x ∈ K))
    (e : EndSigns b q B) (ht : t ∈ Icc b.start b.stop) (N : ℕ) (α : Word) :
    b.mass (geoTerm q α) t ≤ μ b q t ^ (-(4:ℝ)/5) * first b q α t +
      sourceFactor M H (μ b q t) * b.mass (sourceSq q α) t +
      geoCost P F B * μ b q t ^ (-(1:ℝ)/2) * b.mass (raw q N α) t := by
  let m := μ b q t
  let C := geoCost P F B * m ^ (-(1:ℝ)/2)
  let L := sourceFactor M H m
  let r := m ^ (-(4:ℝ)/5)
  have hv := ((h.geometric α).joint .t).const_mul r
  have he := (source_joint h α).const_mul L
  have hu := (raw_joint h N α).const_mul C
  have hh := mass_at (geo_joint h α) ((hv.add he).add hu) ht (by
    intro z hz
    have hs := h.smooth t ht z hz
    have hp := h.clock.pos t ht
    have hc := coefficient_bound hs v s hF (hk _ ht _ hz) (h.derivative _ ht _ hz)
      (h.upper _ ht _ hz) (slope_bound h e _ ht _ hz) hp (h.lower ht hz) N α
    exact combined hs (h.upper _ ht _ hz) g (hk _ ht _ hz) hp N α hc)
  rw [(hv.add he).mass_add hu ht,hv.mass_add he ht,
    b.mass_const_mul,b.mass_const_mul,b.mass_const_mul] at hh
  apply hh.trans
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  have hw : 0 ≤ b.mass (Value.density q α) t :=
    Box.mass_nonneg (fun _ _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) ht
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw)
    (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

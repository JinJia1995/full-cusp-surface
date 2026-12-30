import MHDFourCusp.TiltedJointMixedWork

/-!
# The signed top row throughout the entrance window

One extra unit of ε/m covers the subcritical error in the signed rate.
The order only occurs in the admissible rate error and in the coefficient
of the integrable power. The leading price is fixed before the order,
and uses the actual tilted time density.
-/
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set
open LowerMaterial
open Recovery.Product
open StripNorm (topWords)
open scoped ContDiff

private theorem fine_price {m ε N l a F Y R D w v κ : ℝ}
    (hm : 0 < m) (he : 0 < ε) (hn : 0 < N) (hl : 0 ≤ l) (hl₁ : l ≤ N)
    (ha : a ≤ 1/100) (hd : 0 ≤ D) (hw : 0 ≤ w)
    (hf : F ≤ 2 * l * ((21/20)*(-v/m) + (1+a)*(ε/(4*N*m))) * D + (Y+R)) :
    w*F ≤ (2*(1+1/20)*l*(-v/m)+(κ+1)*ε/m)*(w*D) +
      (w*Y + (w*|R| - κ*ε/m*(w*D))) := by
  have ha' : 1+a ≤ 2 := by linarith only [ha]
  have he' : 2*l*(1+a)*(ε/(4*N*m)) ≤ ε/m := by
    calc
      _ ≤ 2*N*2*(ε/(4*N*m)) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left ha' (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl₁ (by norm_num)) (by norm_num)))
        (by positivity)
      _ = _ := by field_simp; ring
  have h₁ := mul_le_mul_of_nonneg_right he' hd
  have h₂ : F ≤ (2*(1+1/20)*l*(-v/m) + ε/m)*D + (Y + |R|) := by
    linarith only [hf,h₁,le_abs_self R]
  exact (mul_le_mul_of_nonneg_left h₂ hw).trans_eq (by ring)

private theorem fine_collect {f d a y r w C₁ C₂ ε m S : ℝ}
    (hf : f ≤ d+(y+(r-a*w)))
    (hy : y ≤ C₁*ε^5*m^(-(9:ℝ)/10)*S^2)
    (hr : r ≤ a*w+C₂*ε^5*m^(-(9:ℝ)/10)*S^2) :
    f-d ≤ (C₁+C₂)*ε^5*m^(-(9:ℝ)/10)*S^2 := by
  linarith only [hf,hy,hr]

private theorem fine_sum {k : Cut} {w : RowBounds} {x : Point} {m ε M L c P A B K C v : ℝ}
    (r : (k.row w x m ε M L P A).Regular) (h : k.Core x m ε M L c P A B K C)
    (hg : k.Germs x) (hclock : ContDiff ℝ ∞ k.g) (ha : k.smallAngle K x)
    (hn : 23 ≤ k.N) (hv : v ≤ 0)
    (hplus : k.compression x / k.q.J (k.F x) ≤ (101/100)*(-v/m) + ε/(4*(k.N:ℝ)*m))
    (κ : ℝ) :
    let d := k.row w x m ε M L P A
    let I := topWords Index k.N
    (∑ α ∈ I, m^(2*power α) * k.fineWork α x) ≤ k.topCharge m v ((κ+1)*ε) x +
      ((∑ α ∈ I, d.topWeight α * k.mixedWork α x) +
        ((∑ α ∈ I, d.topWeight α * |d.topRestWork α|) -
          κ*ε/m*(∑ α ∈ I, d.topWeight α * d.topDensity α))) := by
  intro d I
  have hn' : 0 < (k.N:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold topCharge
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro α hα
  have hlen : α.length = k.N := StripNorm.mem_topWords.mp hα
  have hα' : 2 ≤ α.length := by omega
  exact fine_price (κ := κ) r.lower r.amp hn' (Nat.cast_nonneg _) (d.count_top hlen none)
    (h.angle_loss ha) (h.point.top_nonneg α) (d.topWeight_nonneg r α)
    (h.signed_fine hg r hclock ha hv hplus α hα')

theorem fine_family (b : NativeData.TopBasis) {D R : ℝ} {W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (reg : NormalRows.Region (symbols b.e) b.K W)
    (hX : IsCompact X) (hD : 1 ≤ D) (hR : 0 ≤ R) :
    ∃ ε₀ > (0:ℝ), ∃ κ, 0 ≤ κ ∧ ∀ (n : NativeData.TopOrder) (P : ℝ), 1 ≤ n.U → 23 ≤ n.N →
      ∃ F, 0 ≤ F ∧ ∀ ψ, Ξ.Mem ψ → ∀ (k : Cut) (w : RowBounds) (x : Point) (m ε M L c A B K C v : ℝ),
        let d := k.row w x m ε M L P A
        d.basis = b → d.order = n → k.t = t → k.g = lowerLapse ψ ε → x ∈ X →
        d.Regular → 1/2 ≤ k.g x → SmallCoefficient.Low k.q (k.F x) ε D →
        ε ≤ ε₀ → m ≤ R*ε^50 → k.Core x m ε M L c P A B K C → k.Germs x →
        k.smallAngle K x → v ≤ 0 →
        k.compression x / k.q.J (k.F x) ≤ (101/100)*(-v/m) + ε/(4*(k.N:ℝ)*m) →
        k.fineExcess m v (κ*ε) x ≤ F*ε^5*m^(-(9:ℝ)/10)*(k.packed ε m x)^2 := by
  obtain ⟨ε₀,hε,κ,hκ,hr⟩ := NativeData.top_rest_flux_family b t Ξ reg hX hD hR
  refine ⟨ε₀,hε,κ+1,by positivity,?_⟩
  intro n P hu hn
  obtain ⟨C₁,h₁,hM⟩ := mixed_family b n P t Ξ reg.compact
    (fun z hz => reg.smooth z (reg.inside hz)) hX hu hn
  obtain ⟨C₂,h₂,hR'⟩ := hr n hu hn
  refine ⟨C₁*R^((1:ℝ)/10)+C₂,by positivity,?_⟩
  intro ψ hmem k w x m ε M L c A B K C v d hb ho ht hg hx r hl low he hcap h hG ha hv hp
  have hmix := (hM ψ hmem k w x m ε M L A hb ho ht hg hx r).trans (d.fee_window r h₁ hR hcap)
  have hrest := hR' ψ hmem d hb ho ht hg hx r hl low he hcap
  have hclock : ContDiff ℝ ∞ k.g := by
    rw [hg]
    exact contDiff_const.add (contDiff_const.mul hmem.smooth)
  have hn' : 23 ≤ k.N := by rw [← ho] at hn; exact hn
  exact fine_collect (fine_sum r h hG hclock ha hn' hv hp κ) hmix hrest

theorem fine_window (b : NativeData.TopBasis) {D R : ℝ} {W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (reg : NormalRows.Region (symbols b.e) b.K W)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) (hD : 1 ≤ D) (hR : 0 ≤ R) :
    ∃ ε₀ > (0:ℝ), ∃ κ, 0 ≤ κ ∧ ∀ (n : NativeData.TopOrder) (P : ℝ), 1 ≤ n.U → 23 ≤ n.N →
      ∃ F, 0 ≤ F ∧ ∀ (k : Cut) (w : RowBounds) (x : Point) (m ε M L c A B K C v : ℝ),
        let d := k.row w x m ε M L P A
        d.basis = b → d.order = n → k.t = t → k.g = lowerLapse ψ ε → x ∈ X →
        d.Regular → 1/2 ≤ k.g x → SmallCoefficient.Low k.q (k.F x) ε D →
        ε ≤ ε₀ → m ≤ R*ε^50 → k.Core x m ε M L c P A B K C → k.Germs x →
        k.smallAngle K x → v ≤ 0 →
        k.compression x / k.q.J (k.F x) ≤ (101/100)*(-v/m) + ε/(4*(k.N:ℝ)*m) →
        k.fineExcess m v (κ*ε) x ≤ F*ε^5*m^(-(9:ℝ)/10)*(k.packed ε m x)^2 := by
  obtain ⟨ε₀,hε,κ,hκ,h⟩ := fine_family b t (.fixed ψ hψ) reg hX hD hR
  refine ⟨ε₀,hε,κ,hκ,?_⟩
  intro n P hu hn
  obtain ⟨F,hF,hf⟩ := h n P hu hn
  exact ⟨F,hF,hf ψ (ClockProfiles.fixed_mem ψ hψ)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.fine_window

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.fine_family

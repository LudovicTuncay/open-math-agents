import OMAReductions.R_oeis_a248008_R2

-- Credit: @LudovicTuncay
open ArithmeticFunction

namespace OMA.A248008Second

lemma split_factor {l a c u s n m : ℕ} (hl : l.Prime) (hu : ¬ l ∣ u)
    (hs : s + (l-1)*n = l^c*u)
    (hm : m+n = ArithmeticFunction.sigma 1 (l^(a+c)) * s) :
    ∃ w, m = l^c*w ∧ ¬ l ∣ w := by
  have hl2 := hl.two_le
  have hgeom : (l - 1) * ArithmeticFunction.sigma 1 (l ^ (a + c)) + 1 = l ^ (a + c + 1) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hl, mul_comm]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ l)] using geom_sum_mul_add (l - 1) (a + c + 1)
  have heq : (l - 1) * m + l^c * u = l^c * (l^(a + 1) * s) := calc
    _ = (l - 1) * (m + n) + s := by rw [← hs]; ring
    _ = ((l - 1) * ArithmeticFunction.sigma 1 (l^(a+c)) + 1) * s := by rw [hm]; ring
    _ = _ := by rw [hgeom, show a + c + 1 = c + (a + 1) by omega, pow_add]; ring
  have hd : l^c ∣ (l - 1)*m := (Nat.dvd_add_iff_left (dvd_mul_right (l^c) u)).mpr
    (heq ▸ dvd_mul_right _ _)
  have hcop : Nat.Coprime l (l-1) := hl.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by omega : 0 < l-1) h
    omega
  obtain ⟨w, hw⟩ := (hcop.pow_left c).dvd_of_dvd_mul_left hd
  refine ⟨w, hw, fun h => hu ?_⟩
  have hw_sum : (l - 1)*w + u = l^(a+1)*s := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos c)
    calc
      _ = (l-1)*m + l^c*u := by rw [hw]; ring
      _ = _ := heq
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h (l-1))).mpr
  rw [hw_sum, pow_succ]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _


lemma sigma_factor {l a c V R w : ℕ} (hl : l.Prime)
    (hlV : ¬ l ∣ V) (hlR : ¬ l ∣ R) (hlw : ¬ l ∣ w)
    (hVR : V.Coprime R) (hVw : V.Coprime w) :
    sigma 1 (l ^ (a + c)) * sigma 1 V ∣ sigma 1 ((l ^ c * w) * (l ^ a * V * R)) := by
  have h₁ := (hl.coprime_iff_not_dvd.mpr hlV).pow_left (a + c)
  have h₂ := ((hl.coprime_iff_not_dvd.mpr hlR).mul_right
    (hl.coprime_iff_not_dvd.mpr hlw)).pow_left (a + c)
  have h := h₂.mul_left (hVR.mul_right hVw)
  rw [show (l ^ c * w) * (l ^ a * V * R) = (l ^ (a+c) * V) * (R * w) by rw [pow_add]; ac_rfl,
    isMultiplicative_sigma.map_mul_of_coprime h, isMultiplicative_sigma.map_mul_of_coprime h₁]
  exact dvd_mul_right _ _

end OMA.A248008Second

theorem OMA.solution : OMA.R_oeis_a248008_R2.H2 := by
  intro l a c u V R hl hlV hlR hVR hV hu hs hsV hpos
  let n := l ^ a * V * R
  let m := sigma 1 (l ^ (a + c)) * sigma 1 V - n
  have hm : m + n = sigma 1 (l ^ (a + c)) * sigma 1 V := Nat.sub_add_cancel hpos.le
  obtain ⟨w, hmw, hlw⟩ := OMA.A248008Second.split_factor hl hu hs hm
  have hsum : (m + n).Coprime V := hm ▸ hsV.mul_left hV.symm
  have hcop : m.Coprime V := by
    rw [show n = (l ^ a * R) * V by dsimp [n]; ring,
      Nat.coprime_add_mul_right_left] at hsum
    exact hsum
  have hVw : V.Coprime w := Nat.Coprime.of_dvd_right
    (show w ∣ m by rw [hmw]; exact dvd_mul_left _ _) hcop.symm
  refine ⟨m, Nat.sub_pos_of_lt hpos, ?_⟩
  change m + n ∣ sigma 1 (m * n)
  rw [hm, hmw]
  exact OMA.A248008Second.sigma_factor hl hlV hlR hlw hVR hVw

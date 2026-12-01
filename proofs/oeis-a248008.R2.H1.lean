import OMAReductions.R_oeis_a248008_R2

-- Credit: @LudovicTuncay
open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a248008_R2.H1 := by
  intro n D hlt hcop hdiv
  refine ⟨D - n, Nat.sub_pos_of_lt hlt, ?_⟩
  have hc : (D - n).Coprime n := (Nat.coprime_sub_self_left hlt.le).mpr hcop
  rw [Nat.sub_add_cancel hlt.le, isMultiplicative_sigma.map_mul_of_coprime hc]
  exact dvd_mul_of_dvd_right hdiv _

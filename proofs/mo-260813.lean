import OMAStatements.S_mo_260813

-- Credit: @lania980. The modular line lifts to equality throughout the specified box.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, hpos, hmod, hx, hy⟩
  have : 22 * (245 * m % 1213) = 27 * (1188 * m % 1213) := by omega
  omega

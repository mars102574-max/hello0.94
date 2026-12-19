import Direct300.Schedule

namespace Direct300.S6134

def slice : Slice := ⟨21417570844, 21420903972, 71411159990, 71422803940, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208321 := by decide +kernel

def plan : Schedule 21417570844 21420903972 71411159990 71422803940 :=
  .leaf slice bounds.1

end Direct300.S6134

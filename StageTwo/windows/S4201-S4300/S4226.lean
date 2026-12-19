import Direct300.Schedule

namespace Direct300.S4226

def slice : Slice := ⟨15009059926, 15012448238, 49194350821, 49205995828, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211770 := by decide +kernel

def plan : Schedule 15009059926 15012448238 49194350821 49205995828 :=
  .leaf slice bounds.1

end Direct300.S4226

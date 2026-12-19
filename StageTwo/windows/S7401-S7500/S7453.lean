import Direct300.Schedule

namespace Direct300.S7453

def slice : Slice := ⟨25794865261, 25798170390, 86769529254, 86781173206, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206571 := by decide +kernel

def plan : Schedule 25794865261 25798170390 86769529254 86781173206 :=
  .leaf slice bounds.1

end Direct300.S7453

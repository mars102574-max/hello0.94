import Direct300.Schedule

namespace Direct300.S2020

def slice : Slice := ⟨7425197136, 7428699577, 23505460019, 23517105029, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218903 := by decide +kernel

def plan : Schedule 7425197136 7428699577 23505460019 23517105029 :=
  .leaf slice bounds.1

end Direct300.S2020

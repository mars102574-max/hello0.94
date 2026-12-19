import Direct300.Schedule

namespace Direct300.S1848

def slice : Slice := ⟨6821562802, 6825079512, 21502518400, 21514163407, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219795 := by decide +kernel

def plan : Schedule 6821562802 6825079512 21502518400 21514163407 :=
  .leaf slice bounds.1

end Direct300.S1848

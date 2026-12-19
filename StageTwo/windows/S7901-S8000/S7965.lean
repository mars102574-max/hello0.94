import Direct300.Schedule

namespace Direct300.S7965

def slice : Slice := ⟨27484648343, 27487944024, 92731231352, 92742875299, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205981 := by decide +kernel

def plan : Schedule 27484648343 27487944024 92731231352 92742875299 :=
  .leaf slice bounds.1

end Direct300.S7965

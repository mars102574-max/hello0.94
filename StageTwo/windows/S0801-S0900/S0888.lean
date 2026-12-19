import Direct300.Schedule

namespace Direct300.S0888

def slice : Slice := ⟨3395881275, 3399515851, 10327299531, 10338931500, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227161 := by decide +kernel

def plan : Schedule 3395881275 3399515851 10327299531 10338931500 :=
  .leaf slice bounds.1

end Direct300.S0888

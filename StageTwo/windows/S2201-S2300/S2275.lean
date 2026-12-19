import Direct300.Schedule

namespace Direct300.S2275

def slice : Slice := ⟨8315869000, 8319352555, 26474937423, 26486582435, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217723 := by decide +kernel

def plan : Schedule 8315869000 8319352555 26474937423 26486582435 :=
  .leaf slice bounds.1

end Direct300.S2275

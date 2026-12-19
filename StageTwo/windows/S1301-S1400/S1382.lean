import Direct300.Schedule

namespace Direct300.S1382

def slice : Slice := ⟨5172290643, 5175854751, 16075944005, 16087589014, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222757 := by decide +kernel

def plan : Schedule 5172290643 5175854751 16075944005 16087589014 :=
  .leaf slice bounds.1

end Direct300.S1382

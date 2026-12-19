import Direct300.Schedule

namespace Direct300.S8815

def slice : Slice := ⟨30279789516, 30283070882, 102628588345, 102640232293, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205086 := by decide +kernel

def plan : Schedule 30279789516 30283070882 102628588345 102640232293 :=
  .leaf slice bounds.1

end Direct300.S8815

import Direct300.Schedule

namespace Direct300.S5365

def slice : Slice := ⟨18847059130, 18850411785, 62456962897, 62468606846, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209541 := by decide +kernel

def plan : Schedule 18847059130 18850411785 62456962897 62468606846 :=
  .leaf slice bounds.1

end Direct300.S5365

import Direct300.Schedule

namespace Direct300.S2936

def slice : Slice := ⟨10604737193, 10608180892, 34172288656, 34183933667, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215232 := by decide +kernel

def plan : Schedule 10604737193 10608180892 34172288656 34183933667 :=
  .leaf slice bounds.1

end Direct300.S2936

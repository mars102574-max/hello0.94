import Direct300.Schedule

namespace Direct300.S7625

def slice : Slice := ⟨26363068312, 26366370191, 88772288552, 88783932504, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206368 := by decide +kernel

def plan : Schedule 26363068312 26366370191 88772288552 88783932504 :=
  .leaf slice bounds.1

end Direct300.S7625

import Direct300.Schedule

namespace Direct300.S1555

def slice : Slice := ⟨5787177953, 5790722672, 18090530638, 18102175647, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221545 := by decide +kernel

def plan : Schedule 5787177953 5790722672 18090530638 18102175647 :=
  .leaf slice bounds.1

end Direct300.S1555

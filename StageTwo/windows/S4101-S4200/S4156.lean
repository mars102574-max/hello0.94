import Direct300.Schedule

namespace Direct300.S4156

def slice : Slice := ⟨14771789485, 14775180299, 48379200161, 48390845168, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211926 := by decide +kernel

def plan : Schedule 14771789485 14775180299 48379200161 48390845168 :=
  .leaf slice bounds.1

end Direct300.S4156

import Direct300.Schedule

namespace Direct300.S2515

def slice : Slice := ⟨9150002043, 9153469818, 29269739688, 29281384695, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216736 := by decide +kernel

def plan : Schedule 9150002043 9153469818 29269739688 29281384695 :=
  .leaf slice bounds.1

end Direct300.S2515

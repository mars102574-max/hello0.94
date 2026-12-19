import Direct300.Schedule

namespace Direct300.S4244

def slice : Slice := ⟨15070044144, 15073431820, 49403960991, 49415605998, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211730 := by decide +kernel

def plan : Schedule 15070044144 15073431820 49403960991 49415605998 :=
  .leaf slice bounds.1

end Direct300.S4244

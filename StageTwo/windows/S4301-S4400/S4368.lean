import Direct300.Schedule

namespace Direct300.S4368

def slice : Slice := ⟨15489849984, 15493233357, 50847942159, 50859587169, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211461 := by decide +kernel

def plan : Schedule 15489849984 15493233357 50847942159 50859587169 :=
  .leaf slice bounds.1

end Direct300.S4368

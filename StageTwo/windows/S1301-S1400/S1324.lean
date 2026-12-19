import Direct300.Schedule

namespace Direct300.S1324

def slice : Slice := ⟨4965364522, 4968935730, 15400533457, 15412178466, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223201 := by decide +kernel

def plan : Schedule 4965364522 4968935730 15400533457 15412178466 :=
  .leaf slice bounds.1

end Direct300.S1324

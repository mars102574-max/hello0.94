import Direct300.Schedule

namespace Direct300.S1539

def slice : Slice := ⟨5730448090, 5733994501, 17904210486, 17915855495, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221651 := by decide +kernel

def plan : Schedule 5730448090 5733994501 17904210486 17915855495 :=
  .leaf slice bounds.1

end Direct300.S1539

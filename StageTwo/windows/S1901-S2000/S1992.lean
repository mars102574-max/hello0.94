import Direct300.Schedule

namespace Direct300.S1992

def slice : Slice := ⟨7327096529, 7330601200, 23179399756, 23191044765, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219042 := by decide +kernel

def plan : Schedule 7327096529 7330601200 23179399756 23191044765 :=
  .leaf slice bounds.1

end Direct300.S1992

import Direct300.Schedule

namespace Direct300.S4129

def slice : Slice := ⟨14680223825, 14683615617, 48064784905, 48076429914, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211987 := by decide +kernel

def plan : Schedule 14680223825 14683615617 48064784905 48076429914 :=
  .leaf slice bounds.1

end Direct300.S4129

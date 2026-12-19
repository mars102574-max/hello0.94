import Direct300.Schedule

namespace Direct300.S2861

def slice : Slice := ⟨10346308409, 10349756110, 33298912950, 33310557958, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215482 := by decide +kernel

def plan : Schedule 10346308409 10349756110 33298912950 33310557958 :=
  .leaf slice bounds.1

end Direct300.S2861

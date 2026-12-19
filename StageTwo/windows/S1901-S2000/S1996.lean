import Direct300.Schedule

namespace Direct300.S1996

def slice : Slice := ⟨7341114734, 7344619084, 23225979796, 23237624803, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 219022 := by decide +kernel

def plan : Schedule 7341114734 7344619084 23225979796 23237624803 :=
  .leaf slice bounds.1

end Direct300.S1996

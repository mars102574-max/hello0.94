import Direct300.Schedule

namespace Direct300.S6964

def slice : Slice := ⟨24176309248, 24179624080, 81075637995, 81087281945, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207177 := by decide +kernel

def plan : Schedule 24176309248 24179624080 81075637995 81087281945 :=
  .leaf slice bounds.1

end Direct300.S6964

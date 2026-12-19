import Direct300.Schedule

namespace Direct300.S6220

def slice : Slice := ⟨21704133933, 21707465044, 72412539637, 72424183586, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208195 := by decide +kernel

def plan : Schedule 21704133933 21707465044 72412539637 72424183586 :=
  .leaf slice bounds.1

end Direct300.S6220

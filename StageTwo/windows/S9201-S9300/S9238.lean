import Direct300.Schedule

namespace Direct300.S9238

def slice : Slice := ⟨31666408098, 31669682888, 107553978945, 107565622895, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204675 := by decide +kernel

def plan : Schedule 31666408098 31669682888 107553978945 107565622895 :=
  .leaf slice bounds.1

end Direct300.S9238

import Direct300.Schedule

namespace Direct300.S9336

def slice : Slice := ⟨31987265748, 31990539061, 108695085987, 108706729936, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204583 := by decide +kernel

def plan : Schedule 31987265748 31990539061 108695085987 108706729936 :=
  .leaf slice bounds.1

end Direct300.S9336

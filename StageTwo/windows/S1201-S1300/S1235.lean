import Direct300.Schedule

namespace Direct300.S1235

def slice : Slice := ⟨4647012293, 4650595084, 14364127618, 14375772629, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223925 := by decide +kernel

def plan : Schedule 4647012293 4650595084 14364127618 14375772629 :=
  .leaf slice bounds.1

end Direct300.S1235

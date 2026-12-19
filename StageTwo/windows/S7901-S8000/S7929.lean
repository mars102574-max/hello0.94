import Direct300.Schedule

namespace Direct300.S7929

def slice : Slice := ⟨27365991923, 27369288247, 92312049174, 92323693121, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206021 := by decide +kernel

def plan : Schedule 27365991923 27369288247 92312049174 92323693121 :=
  .leaf slice bounds.1

end Direct300.S7929

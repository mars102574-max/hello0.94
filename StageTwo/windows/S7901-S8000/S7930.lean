import Direct300.Schedule

namespace Direct300.S7930

def slice : Slice := ⟨27369288247, 27372584553, 92323693121, 92335337070, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206020 := by decide +kernel

def plan : Schedule 27369288247 27372584553 92323693121 92335337070 :=
  .leaf slice bounds.1

end Direct300.S7930

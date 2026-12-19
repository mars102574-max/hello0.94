import Direct300.Schedule

namespace Direct300.S0311

def slice : Slice := ⟨1253452323, 1257285542, 3613078063, 3624738329, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 239577 := by decide +kernel

def plan : Schedule 1253452323 1257285542 3613078063 3624738329 :=
  .leaf slice bounds.1

end Direct300.S0311

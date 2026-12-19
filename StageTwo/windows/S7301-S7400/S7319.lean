import Direct300.Schedule

namespace Direct300.S7319

def slice : Slice := ⟨25351803893, 25355111610, 85209240034, 85220883983, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206733 := by decide +kernel

def plan : Schedule 25351803893 25355111610 85209240034 85220883983 :=
  .leaf slice bounds.1

end Direct300.S7319

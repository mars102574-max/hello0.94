import Direct300.Schedule

namespace Direct300.S6331

def slice : Slice := ⟨22073746091, 22077074644, 73705018020, 73716661972, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208035 := by decide +kernel

def plan : Schedule 22073746091 22077074644 73705018020 73716661972 :=
  .leaf slice bounds.1

end Direct300.S6331

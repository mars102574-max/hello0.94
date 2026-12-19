import Direct300.Schedule

namespace Direct300.S2564

def slice : Slice := ⟨9319850322, 9323315078, 29840345152, 29851990161, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216548 := by decide +kernel

def plan : Schedule 9319850322 9323315078 29840345152 29851990161 :=
  .leaf slice bounds.1

end Direct300.S2564

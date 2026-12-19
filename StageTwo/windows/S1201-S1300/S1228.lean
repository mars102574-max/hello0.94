import Direct300.Schedule

namespace Direct300.S1228

def slice : Slice := ⟨4621928962, 4625512703, 14282612553, 14294257564, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223984 := by decide +kernel

def plan : Schedule 4621928962 4625512703 14282612553 14294257564 :=
  .leaf slice bounds.1

end Direct300.S1228

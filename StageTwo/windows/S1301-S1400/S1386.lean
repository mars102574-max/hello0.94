import Direct300.Schedule

namespace Direct300.S1386

def slice : Slice := ⟨5186546359, 5190109990, 16122524043, 16134169054, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222727 := by decide +kernel

def plan : Schedule 5186546359 5190109990 16122524043 16134169054 :=
  .leaf slice bounds.1

end Direct300.S1386

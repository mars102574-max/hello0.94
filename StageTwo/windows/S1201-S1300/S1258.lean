import Direct300.Schedule

namespace Direct300.S1258

def slice : Slice := ⟨4729382502, 4732962215, 14631962835, 14643607848, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 223733 := by decide +kernel

def plan : Schedule 4729382502 4732962215 14631962835 14643607848 :=
  .leaf slice bounds.1

end Direct300.S1258

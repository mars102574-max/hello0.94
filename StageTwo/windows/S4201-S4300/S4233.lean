import Direct300.Schedule

namespace Direct300.S4233

def slice : Slice := ⟨15032777371, 15036165436, 49275865885, 49287510895, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211755 := by decide +kernel

def plan : Schedule 15032777371 15036165436 49275865885 49287510895 :=
  .leaf slice bounds.1

end Direct300.S4233

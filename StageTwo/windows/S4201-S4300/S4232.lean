import Direct300.Schedule

namespace Direct300.S4232

def slice : Slice := ⟨15029389271, 15032777371, 49264220877, 49275865885, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211757 := by decide +kernel

def plan : Schedule 15029389271 15032777371 49264220877 49275865885 :=
  .leaf slice bounds.1

end Direct300.S4232

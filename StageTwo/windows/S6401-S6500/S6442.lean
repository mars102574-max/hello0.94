import Direct300.Schedule

namespace Direct300.S6442

def slice : Slice := ⟨22443076875, 22446402916, 74997496407, 75009140354, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207878 := by decide +kernel

def plan : Schedule 22443076875 22446402916 74997496407 75009140354 :=
  .leaf slice bounds.1

end Direct300.S6442

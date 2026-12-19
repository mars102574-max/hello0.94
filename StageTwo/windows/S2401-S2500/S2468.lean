import Direct300.Schedule

namespace Direct300.S2468

def slice : Slice := ⟨8986945849, 8990416582, 28722424243, 28734069253, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216921 := by decide +kernel

def plan : Schedule 8986945849 8990416582 28722424243 28734069253 :=
  .leaf slice bounds.1

end Direct300.S2468

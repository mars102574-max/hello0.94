import Direct300.Schedule

namespace Direct300.S2467

def slice : Slice := ⟨8983475053, 8986945849, 28710779236, 28722424243, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216925 := by decide +kernel

def plan : Schedule 8983475053 8986945849 28710779236 28722424243 :=
  .leaf slice bounds.1

end Direct300.S2467

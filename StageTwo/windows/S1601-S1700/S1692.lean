import Direct300.Schedule

namespace Direct300.S1692

def slice : Slice := ⟨6271854757, 6275385722, 19685896928, 19697541937, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220686 := by decide +kernel

def plan : Schedule 6271854757 6275385722 19685896928 19697541937 :=
  .leaf slice bounds.1

end Direct300.S1692

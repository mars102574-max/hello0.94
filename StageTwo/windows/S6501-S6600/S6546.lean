import Direct300.Schedule

namespace Direct300.S6546

def slice : Slice := ⟨22788865882, 22792189613, 76208467144, 76220111092, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207734 := by decide +kernel

def plan : Schedule 22788865882 22792189613 76208467144 76220111092 :=
  .leaf slice bounds.1

end Direct300.S6546

import Direct300.Schedule

namespace Direct300.S6301

def slice : Slice := ⟨21973878885, 21977208124, 73355699542, 73367343490, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208078 := by decide +kernel

def plan : Schedule 21973878885 21977208124 73355699542 73367343490 :=
  .leaf slice bounds.1

end Direct300.S6301

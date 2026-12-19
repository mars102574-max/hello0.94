import Direct300.Schedule

namespace Direct300.S9240

def slice : Slice := ⟨31672957663, 31676232422, 107577266844, 107588910792, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204673 := by decide +kernel

def plan : Schedule 31672957663 31676232422 107577266844 107588910792 :=
  .leaf slice bounds.1

end Direct300.S9240

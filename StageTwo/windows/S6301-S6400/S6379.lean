import Direct300.Schedule

namespace Direct300.S6379

def slice : Slice := ⟨22233490918, 22236818378, 74263927595, 74275571540, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 207967 := by decide +kernel

def plan : Schedule 22233490918 22236818378 74263927595 74275571540 :=
  .leaf slice bounds.1

end Direct300.S6379

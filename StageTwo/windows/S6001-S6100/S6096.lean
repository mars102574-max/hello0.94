import Direct300.Schedule

namespace Direct300.S6096

def slice : Slice := ⟨21290894421, 21294228451, 70968689910, 70980333862, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208377 := by decide +kernel

def plan : Schedule 21290894421 21294228451 70968689910 70980333862 :=
  .leaf slice bounds.1

end Direct300.S6096

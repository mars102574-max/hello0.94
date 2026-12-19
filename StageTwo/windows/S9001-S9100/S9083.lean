import Direct300.Schedule

namespace Direct300.S9083

def slice : Slice := ⟨31158631254, 31161908415, 105749166789, 105760810737, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204823 := by decide +kernel

def plan : Schedule 31158631254 31161908415 105749166789 105760810737 :=
  .leaf slice bounds.1

end Direct300.S9083

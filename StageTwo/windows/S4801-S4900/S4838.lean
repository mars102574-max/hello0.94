import Direct300.Schedule

namespace Direct300.S4838

def slice : Slice := ⟨17076265012, 17079632893, 56320601562, 56332245508, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210493 := by decide +kernel

def plan : Schedule 17076265012 17079632893 56320601562 56332245508 :=
  .leaf slice bounds.1

end Direct300.S4838

import Direct300.Schedule

namespace Direct300.S4839

def slice : Slice := ⟨17079632893, 17083000745, 56332245508, 56343889460, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210491 := by decide +kernel

def plan : Schedule 17079632893 17083000745 56332245508 56343889460 :=
  .leaf slice bounds.1

end Direct300.S4839

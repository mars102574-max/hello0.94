import Direct300.Schedule

namespace Direct300.S2493

def slice : Slice := ⟨9073695170, 9077164322, 29013549481, 29025194490, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216822 := by decide +kernel

def plan : Schedule 9073695170 9077164322 29013549481 29025194490 :=
  .leaf slice bounds.1

end Direct300.S2493

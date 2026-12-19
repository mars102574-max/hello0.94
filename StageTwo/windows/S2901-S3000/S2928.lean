import Direct300.Schedule

namespace Direct300.S2928

def slice : Slice := ⟨10577185709, 10580629829, 34079128582, 34090773591, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215258 := by decide +kernel

def plan : Schedule 10577185709 10580629829 34079128582 34090773591 :=
  .leaf slice bounds.1

end Direct300.S2928

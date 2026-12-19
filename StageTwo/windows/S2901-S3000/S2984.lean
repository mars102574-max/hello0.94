import Direct300.Schedule

namespace Direct300.S2984

def slice : Slice := ⟨10769975707, 10773416901, 34731249111, 34742894117, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 215075 := by decide +kernel

def plan : Schedule 10769975707 10773416901 34731249111 34742894117 :=
  .leaf slice bounds.1

end Direct300.S2984

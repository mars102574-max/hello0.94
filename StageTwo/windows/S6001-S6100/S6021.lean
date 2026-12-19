import Direct300.Schedule

namespace Direct300.S6021

def slice : Slice := ⟨21040774123, 21044109949, 70095393705, 70107037657, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208490 := by decide +kernel

def plan : Schedule 21040774123 21044109949 70095393705 70107037657 :=
  .leaf slice bounds.1

end Direct300.S6021

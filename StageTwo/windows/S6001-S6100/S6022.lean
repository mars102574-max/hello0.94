import Direct300.Schedule

namespace Direct300.S6022

def slice : Slice := ⟨21044109949, 21047445750, 70107037657, 70118681605, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208488 := by decide +kernel

def plan : Schedule 21044109949 21047445750 70107037657 70118681605 :=
  .leaf slice bounds.1

end Direct300.S6022

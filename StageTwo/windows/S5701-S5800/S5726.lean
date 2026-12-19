import Direct300.Schedule

namespace Direct300.S5726

def slice : Slice := ⟨20055633692, 20058976827, 66660428630, 66672072583, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208946 := by decide +kernel

def plan : Schedule 20055633692 20058976827 66660428630 66672072583 :=
  .leaf slice bounds.1

end Direct300.S5726

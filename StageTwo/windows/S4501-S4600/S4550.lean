import Direct300.Schedule

namespace Direct300.S4550

def slice : Slice := ⟨16105014330, 16108391314, 52967144130, 52978788079, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211062 := by decide +kernel

def plan : Schedule 16105014330 16108391314 52967144130 52978788079 :=
  .leaf slice bounds.1

end Direct300.S4550

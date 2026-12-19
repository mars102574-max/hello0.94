import Direct300.Schedule

namespace Direct300.S5295

def slice : Slice := ⟨18612305016, 18615659598, 61641886437, 61653530387, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209662 := by decide +kernel

def plan : Schedule 18612305016 18615659598 61641886437 61653530387 :=
  .leaf slice bounds.1

end Direct300.S5295

import Direct300.Schedule

namespace Direct300.S1680

def slice : Slice := ⟨6229475673, 6233007794, 19546156816, 19557801826, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220758 := by decide +kernel

def plan : Schedule 6229475673 6233007794 19546156816 19557801826 :=
  .leaf slice bounds.1

end Direct300.S1680

import Direct300.Schedule

namespace Direct300.S7092

def slice : Slice := ⟨24600441455, 24603753677, 82566063520, 82577707469, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207014 := by decide +kernel

def plan : Schedule 24600441455 24603753677 82566063520 82577707469 :=
  .leaf slice bounds.1

end Direct300.S7092

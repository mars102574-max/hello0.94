import Direct300.Schedule

namespace Direct300.S7091

def slice : Slice := ⟨24597129213, 24600441455, 82554419572, 82566063520, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207016 := by decide +kernel

def plan : Schedule 24597129213 24600441455 82554419572 82566063520 :=
  .leaf slice bounds.1

end Direct300.S7091
